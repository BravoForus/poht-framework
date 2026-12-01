# Illustrative demo from PoHT 3.0 (https://doi.org/10.5281/zenodo.19034555). Apache-2.0.
# Needs: pip install networkx numpy
import networkx as nx
import numpy as np

# RC1-compliant 6-holon DAG (from PoHT 3.0 paper)
G = nx.DiGraph()
holons = ['h1_parent', 'h2_agent', 'h3_agent', 'h4_downstream', 'h5_collusive', 'h6_collusive']
for h in holons:
 G.add_node(h)

G.add_edges_from([
 ('h1_parent', 'h2_agent'), ('h1_parent', 'h3_agent'),
 ('h2_agent', 'h4_downstream'), ('h3_agent', 'h4_downstream'),
 ('h1_parent', 'h5_collusive'), ('h5_collusive', 'h6_collusive')
])

print("Is DAG (RC1 acyclicity guarantee):", nx.is_directed_acyclic_graph(G))

# 4D embeddings + contextual projection (Policy Authority weights)
np.random.seed(42)
embeddings = {h: np.round(np.random.rand(4) * 0.8 + 0.2, 4) for h in holons}
weights = np.array([0.4, 0.3, 0.2, 0.1])
projections = {h: round(np.dot(embeddings[h], weights), 4) for h in holons}

print("\nContextual Trust Projections:")
for h, p in sorted(projections.items(), key=lambda x: x[1], reverse=True):
 print(f" {h}: {p}")

print("\nCollusion Flag Demo:")
for h in ['h5_collusive', 'h6_collusive']:
 flag = "FLAGGED" if nx.clustering(G.to_undirected())[h] > 0.5 and nx.betweenness_centrality(G)[h] < 0.1 else "clean"
 print(f" {h}: {flag}")
