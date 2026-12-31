module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_fst
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_snd

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

/-- A section of a bundle over a point vanishes if its restrictions along a covering sieve vanish. -/
theorem stackFiniteLocallyFree_section_eq_zero_of_cover (N : StackFiniteLocallyFreeModule X)
    {x : X.toSchPseudofunctor.CoGrothendieck} (n : N.carrier.val.obj (op x)) (R : Sieve x.base)
    (hR : R ∈ Scheme.fppfTopology x.base)
    (h : ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → N.carrier.val.map (restrictPointMap x f).op n = 0) :
    n = 0 := by
  let G := Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor
  let I := Σ T : Scheme.{0}, {f : T ⟶ x.base // R f}
  let P : Presieve x := Presieve.ofArrows (fun i : I => restrictPoint x i.2.1)
    (fun i => restrictPointMap x i.2.1)
  have hP : Sieve.generate P ∈ G.restrictedTopology Scheme.fppfTopology x := by
    refine Precoverage.generate_mem_toGrothendieck ?_
    rw [Precoverage.mem_comap_iff, GrothendieckTopology.mem_toPrecoverage_iff, Presieve.map_ofArrows]
    refine GrothendieckTopology.superset_covering _ ?_ hR
    intro T f hf
    exact ⟨T, 𝟙 T, f, Presieve.ofArrows.mk (⟨T, f, hf⟩ : I), Category.id_comp f⟩
  have hs : Presieve.IsSheaf (G.restrictedTopology Scheme.fppfTopology)
      (N.carrier.val.presheaf ⋙ forget AddCommGrpCat) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      (GrothendieckTopology.HasSheafCompose.isSheaf (F := forget AddCommGrpCat.{0})
        N.carrier.val.presheaf N.carrier.isSheaf)
  have hsep : P.IsSeparatedFor (N.carrier.val.presheaf ⋙ forget AddCommGrpCat) :=
    Presieve.isSeparatedFor_iff_generate.mpr (hs.isSeparated _ hP)
  apply hsep.ext
  rintro _ _ ⟨i⟩
  have h0 : N.carrier.val.map (restrictPointMap x i.2.1).op (0 : N.carrier.val.obj (op x)) = 0 := map_zero _
  exact (h i.2.1 i.2.2).trans h0.symm

/-- Suppose that every frame in one family has a partner in the other with which the equation for a sum
of bundles is the equation for the first component and the vanishing of the second. Then the equation for
the sum holds locally exactly when that for the first component does and the second component is zero. -/
theorem conePointSieve_biprod_iff {N₀ M N : StackFiniteLocallyFreeModule X}
    {δ : N₀.carrier ⟶ M.carrier} {δ' : N₀.carrier ⟶ (stackFiniteLocallyFree_biprod M N).carrier}
    {Good : ∀ (c : RelativeConeEmbeddingChart p) (n : ℕ)
      (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤)) (_ : Fin n → M.carrier.val.obj (op c.point)), Prop}
    {Good' : ∀ (c : RelativeConeEmbeddingChart p) (n : ℕ)
      (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
      (_ : Fin n → (stackFiniteLocallyFree_biprod M N).carrier.val.obj (op c.point)), Prop}
    (down : ∀ c n' w' s', Good' c n' w' s' → ∃ n w s, Good c n w s ∧
      ∀ (x : X.toSchPseudofunctor.CoGrothendieck) (φ : x ⟶ c.point)
        (m : (stackFiniteLocallyFree_biprod M N).carrier.val.obj (op x)),
        ConePointEquationAt c w' δ' s' φ m ↔
          ConePointEquationAt c w δ s φ ((stackFiniteLocallyFree_biprod_fst M N).val.app (op x) m) ∧
            (stackFiniteLocallyFree_biprod_snd M N).val.app (op x) m = 0)
    (up : ∀ c n w s, Good c n w s → ∃ n' w' s', Good' c n' w' s' ∧
      ∀ (x : X.toSchPseudofunctor.CoGrothendieck) (φ : x ⟶ c.point)
        (m : (stackFiniteLocallyFree_biprod M N).carrier.val.obj (op x)),
        ConePointEquationAt c w' δ' s' φ m ↔
          ConePointEquationAt c w δ s φ ((stackFiniteLocallyFree_biprod_fst M N).val.app (op x) m) ∧
            (stackFiniteLocallyFree_biprod_snd M N).val.app (op x) m = 0)
    (x : X.toSchPseudofunctor.CoGrothendieck)
    (m : (stackFiniteLocallyFree_biprod M N).carrier.val.obj (op x)) :
    conePointSieve δ' Good' x m ∈ Scheme.fppfTopology x.base ↔
      conePointSieve δ Good x ((stackFiniteLocallyFree_biprod_fst M N).val.app (op x) m) ∈
          Scheme.fppfTopology x.base ∧
        (stackFiniteLocallyFree_biprod_snd M N).val.app (op x) m = 0 := by
  have n1 : ∀ {T : Scheme.{0}} (f : T ⟶ x.base),
      (stackFiniteLocallyFree_biprod_fst M N).val.app (op (restrictPoint x f))
        ((stackFiniteLocallyFree_biprod M N).carrier.val.map (restrictPointMap x f).op m) =
      M.carrier.val.map (restrictPointMap x f).op ((stackFiniteLocallyFree_biprod_fst M N).val.app (op x) m) :=
    fun f => PresheafOfModules.naturality_apply (stackFiniteLocallyFree_biprod_fst M N).val
      (restrictPointMap x f).op m
  have n2 : ∀ {T : Scheme.{0}} (f : T ⟶ x.base),
      (stackFiniteLocallyFree_biprod_snd M N).val.app (op (restrictPoint x f))
        ((stackFiniteLocallyFree_biprod M N).carrier.val.map (restrictPointMap x f).op m) =
      N.carrier.val.map (restrictPointMap x f).op ((stackFiniteLocallyFree_biprod_snd M N).val.app (op x) m) :=
    fun f => PresheafOfModules.naturality_apply (stackFiniteLocallyFree_biprod_snd M N).val
      (restrictPointMap x f).op m
  constructor
  · intro h
    refine ⟨GrothendieckTopology.superset_covering _ ?_ h,
      stackFiniteLocallyFree_section_eq_zero_of_cover N _ _ h ?_⟩
    · intro T f hf
      obtain ⟨c, n', w', s', hG, φ, hφ⟩ := conePointSieve_apply f |>.mp hf
      obtain ⟨n, w, s, hG', hiff⟩ := down c n' w' s' hG
      have := ((hiff _ φ _).mp hφ).1
      rw [n1] at this
      exact (conePointSieve_apply f).mpr ⟨c, n, w, s, hG', φ, this⟩
    · intro T f hf
      obtain ⟨c, n', w', s', hG, φ, hφ⟩ := conePointSieve_apply f |>.mp hf
      obtain ⟨n, w, s, hG', hiff⟩ := down c n' w' s' hG
      exact (n2 f).symm.trans ((hiff _ φ _).mp hφ).2
  · rintro ⟨h, h0⟩
    refine GrothendieckTopology.superset_covering _ ?_ h
    intro T f hf
    obtain ⟨c, n, w, s, hG, φ, hφ⟩ := conePointSieve_apply f |>.mp hf
    obtain ⟨n', w', s', hG', hiff⟩ := up c n w s hG
    refine (conePointSieve_apply f).mpr ⟨c, n', w', s', hG', φ, (hiff _ φ _).mpr ⟨?_, ?_⟩⟩
    · rw [n1]; exact hφ
    · rw [n2, h0]; exact map_zero _

end HodgeAtoms.Stack
