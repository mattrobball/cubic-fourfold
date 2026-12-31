module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.smooth_base_descent

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

/-- A map represents in one degree a composite of three derived maps if it represents another composite with the same
last map and with an equal composite of the first two. -/
theorem RepresentsInDegree.of_comp_eq {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] {F : A ⥤ B} {hF : F.Additive}
    {L : DerivedCategory A ⥤ DerivedCategory B}
    {α : DerivedCategory.Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q}
    {n : ℤ} {K : CochainComplex A ℤ} {M : B} {Y Y' Z : DerivedCategory B}
    {a : L.obj (DerivedCategory.Q.obj K) ⟶ Y} {b : Y ⟶ Z} {a' : L.obj (DerivedCategory.Q.obj K) ⟶ Y'} {b' : Y' ⟶ Z}
    {k : Z ⟶ (DerivedCategory.singleFunctor B n).obj M} {γ : F.obj (K.X n) ⟶ M}
    (h : RepresentsInDegree F L α n K M (a ≫ b ≫ k) γ) (e : a ≫ b = a' ≫ b') :
    RepresentsInDegree F L α n K M (a' ≫ b' ≫ k) γ := by
  have e' : a ≫ b ≫ k = a' ≫ b' ≫ k := by
    rw [← Category.assoc, e, Category.assoc]
  exact e' ▸ h

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))
local notation "St" => StackInGroupoids.toSchPseudofunctor

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

variable {X B B' : StackInGroupoids.{0}} {q : St X ⟶ St B} {p : St X ⟶ St B'} {r : St B' ⟶ St B}

/-- An embedding chart of `p : X ⟶ B'` is, with the same immersion into the same ambient scheme, an embedding
chart of the composite of `p` with a map `B' ⟶ B`, if composition with this map keeps smooth charts smooth. -/
abbrev RelativeConeEmbeddingChart.changeBase (hr : ∀ (P : Scheme.{0}) (t : St (schemeStack P) ⟶ St B'),
    IsRepresentableWith (HoldsViaSome @Smooth) t → IsRepresentableWith (HoldsViaSome @Smooth) (t ≫ r))
    (a : (𝟙 (St X)) ≫ q ≅ p ≫ r) (c : RelativeConeEmbeddingChart p) : RelativeConeEmbeddingChart q where
  U := c.U
  toSource := c.toSource
  etale := c.etale
  P := c.P
  toTarget := (show St (schemeStack c.P) ⟶ St B' from c.toTarget) ≫ r
  smooth := hr c.P c.toTarget c.smooth
  i := c.i
  isClosedImmersion := c.isClosedImmersion
  overTarget :=
    let g : St (schemeStack c.U) ⟶ St X := c.toSource
    let t : St (schemeStack c.P) ⟶ St B' := c.toTarget
    let e : g ≫ p ≅ schemeStackMap c.i ≫ t := c.overTarget.symm
    ((Bicategory.whiskerRightIso (Bicategory.rightUnitor (a := St (schemeStack c.U)) (b := St X) g) q).symm ≪≫
      Bicategory.associator (a := St (schemeStack c.U)) (b := St X) (c := St X) (d := St B) g (𝟙 (St X)) q ≪≫
        Bicategory.whiskerLeftIso (a := St (schemeStack c.U)) (b := St X) (c := St B) g a ≪≫
        (Bicategory.associator (a := St (schemeStack c.U)) (b := St X) (c := St B') (d := St B) g p r).symm ≪≫
        Bicategory.whiskerRightIso (a := St (schemeStack c.U)) (b := St B') (c := St B) e r ≪≫
        Bicategory.associator (a := St (schemeStack c.U)) (b := St (schemeStack c.P)) (c := St B') (d := St B)
          (schemeStackMap c.i) t r).symm

set_option backward.isDefEq.respectTransparency false in
/-- Two embedding charts, of maps with different targets, with the same scheme over the source and the same immersion
have the same conormal frames for two maps to the two cotangent complexes if these maps have the same
composite with the cotangent maps of the two charts. -/
theorem IsConormalFrame.of_descent_eq (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (hB' : IsAlgebraicStack B') (A : RelativeDmCotangentPresentation q) (A' : RelativeDmCotangentPresentation p)
    {Y Y₀ : Mod(St X)} (d : Y ⟶ Y₀)
    (ψ : DerivedCategory.Q.obj (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) ⟶
      A.cotangentObject hX hB)
    (ψ' : DerivedCategory.Q.obj (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) ⟶
      A'.cotangentObject hX hB')
    (N : StackFiniteLocallyFreeModule X)
    (dualIso : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ Y.dual)
    (c : RelativeConeEmbeddingChart p) (t : StackInGroupoids.Hom (schemeStack c.P) B)
    (ht : IsRepresentableWith (HoldsViaSome @Smooth) t)
    (o : (HodgeAtoms.Stack.ofPresheafHom (yoneda.map c.i) : St (schemeStack c.U) ⟶ St (schemeStack c.P)) ≫
        (show St (schemeStack c.P) ⟶ St B from t) ≅ (show St (schemeStack c.U) ⟶ St X from c.toSource) ≫ q)
    (he : ∀ I : RelativeDmCotangentPresentation (schemeStackMap c.i),
      (dmStackDerivedPullback c.toSource hX
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U))).map ψ' ≫
        (RelativeDmCotangentDescent hX (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)) hB'
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.P)).isAlgebraicStack p (schemeStackMap c.i)
          c.toSource c.toTarget c.overTarget.symm A' I).val =
      (dmStackDerivedPullback c.toSource hX
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U))).map ψ ≫
        (RelativeDmCotangentDescent hX (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)) hB
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.P)).isAlgebraicStack q (schemeStackMap c.i)
          c.toSource t o.symm A I).val)
    {n : ℕ} (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
    (s : Fin n → N.carrier.val.obj (op c.point))
    (h : IsConormalFrame hX hB' A' d ψ' N dualIso c w s) :
    IsConormalFrame hX hB A d ψ N dualIso
      ⟨c.U, c.toSource, c.etale, c.P, t, ht, c.i, c.isClosedImmersion, o⟩ w s := by
  exact (isConormalFrame_iff ..).2 (((isConormalFrame_iff ..).1 h).imp fun M => Exists.imp fun m => Exists.imp fun I =>
    Exists.imp fun b => Exists.imp fun γ => Exists.imp fun y => Exists.imp fun pt => Exists.imp fun ι => Exists.imp fun π =>
    Exists.imp fun t => And.imp_right (And.imp_left fun hrep => hrep.of_comp_eq (he I)))

set_option backward.isDefEq.respectTransparency false in
/-- Let `q : X ⟶ B` be the composite of `p : X ⟶ B'` with a map `B' ⟶ B` which keeps smooth charts smooth. A conormal frame of an embedding
chart of `p` for a map to the cotangent complex of `q` followed by the change of base to the cotangent
complex of `p` is a conormal frame, for the map to the cotangent complex of `q`, of the same chart over `B`. -/
theorem IsConormalFrame.changeBase (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hB' : IsAlgebraicStack B')
    (hr : ∀ (P : Scheme.{0}) (t : St (schemeStack P) ⟶ St B'),
    IsRepresentableWith (HoldsViaSome @Smooth) t → IsRepresentableWith (HoldsViaSome @Smooth) (t ≫ r)) (a : (𝟙 (St X)) ≫ q ≅ p ≫ r)
    (A : RelativeDmCotangentPresentation q) (A' : RelativeDmCotangentPresentation p)
    {Y Y₀ : Mod(St X)} (d : Y ⟶ Y₀)
    (ψ : DerivedCategory.Q.obj (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) ⟶
      A.cotangentObject hX hB)
    (N : StackFiniteLocallyFreeModule X)
    (dualIso : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ Y.dual)
    (c : RelativeConeEmbeddingChart p) {n : ℕ} (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
    (s : Fin n → N.carrier.val.obj (op c.point))
    (h : IsConormalFrame hX hB' A' d (ψ ≫ (dmDerivedPullbackIdentityIso X hX).inv.app (A.cotangentObject hX hB) ≫
      (RelativeDmCotangentDescent hX hX hB hB' q p (𝟙 (St X)) r a A A').val) N dualIso c w s) :
    IsConormalFrame hX hB A d ψ N dualIso (c.changeBase hr a) w s := by
  refine IsConormalFrame.of_descent_eq hX hB hB' A A' d ψ _ N dualIso c _ _ _ (fun I => ?_) w s h
  have key := relativeDmCotangentDescent_changeBase_comp hX
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)) hB hB'
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.P)).isAlgebraicStack q p r a
    (schemeStackMap c.i) c.toSource c.toTarget c.overTarget.symm (c.changeBase hr a).overTarget.symm
    (by simp only [Iso.symm_symm_eq, Iso.self_symm_id_assoc]) A A' I
  rw [Functor.map_comp, Category.assoc]
  exact congrArg (fun z => (dmStackDerivedPullback c.toSource hX
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U))).map ψ ≫ z) key

end HodgeAtoms.Stack
