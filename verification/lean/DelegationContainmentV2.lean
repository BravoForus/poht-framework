universe u

/-- An authority is a predicate over possible operations. -/
abbrev Authority (Action : Type u) := Action → Prop

/-- Pointwise set inclusion for predicate-defined authorities. -/
def Subset {Action : Type u} (A B : Authority Action) : Prop :=
  ∀ x, A x → B x

/-- A valid delegation step cannot grant more than the parent's
    delegable authority. -/
def ValidDelegation {Action : Type u}
    (parent child delegable : Authority Action) : Prop :=
  Subset child delegable ∧ Subset delegable parent

theorem child_authority_within_parent
    {Action : Type u}
    {parent child delegable : Authority Action}
    (h : ValidDelegation parent child delegable) :
    Subset child parent := by
  intro x hx
  exact h.2 x (h.1 x hx)

/-- A path is built by composing individually non-expansive delegation steps. -/
inductive DelegationPath {Action : Type u} :
    Authority Action → Authority Action → Prop
  | refl (A : Authority Action) : DelegationPath A A
  | step {root mid child : Authority Action} :
      DelegationPath root mid →
      Subset child mid →
      DelegationPath root child

theorem delegation_path_nonexpansive
    {Action : Type u}
    {root child : Authority Action}
    (h : DelegationPath root child) :
    Subset child root := by
  induction h with
  | refl =>
      intro x hx
      exact hx
  | step hpath hchild ih =>
      intro x hx
      exact ih x (hchild x hx)

/-- If every delegated authority is contained in the root authority,
    every operation authorised at the leaf is also root-authorised. -/
theorem leaf_authority_within_root
    {Action : Type u}
    {root leaf : Authority Action}
    (h : DelegationPath root leaf) :
    ∀ x, leaf x → root x := by
  exact delegation_path_nonexpansive h
