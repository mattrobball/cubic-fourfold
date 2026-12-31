module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pair_frame
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.free_frame
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.free_refinement
import HodgeAtoms.Nodes.«def».chow.stack_closed_substack_mem_of_reduced_points.point_compatibility
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pair_refinement
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chosen_frame
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_pointFrame {k₀ : Type} [Field k₀]
    {Y' Y B B' : StackOver (Spec (.of k₀))} {n₀ : ℕ} {d : ℤ}
    (hY : IsSeparatedDMFiniteType Y)
    (hB : SmoothAlgebraicStackOfDimension B d)
    (hB' : SmoothAlgebraicStackOfDimension B' (d - n₀))
    (i : StackOver.Hom Y' Y) (hi : IsStackRegularClosedImmersionOfCodimension n₀ i.left)
    (b : StackOver.Hom B Y) (j : StackOver.Hom B' B) (hj : IsClosedImmersion j.left)
    {X : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor}
    (hX : IsDeligneMumford X)
    (A : RelativeDmCotangentPresentation p)
    {K : DerivedCategory Mod(X.toSchPseudofunctor)} (P : GlobalTwoTermPresentation X hX K)
    (m : K ⟶ A.cotangentObject hX hB.1) (N : StackFiniteLocallyFreeModule X)
    (dualIso : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ P.neg.dual)
    (M : StackFiniteLocallyFreeModule X)
    (z : StackPoints X) (hx : stackPointsMap p z ∈ Set.range (stackPointsMap j.left))
    (hy : stackPointsMap b.left (stackPointsMap p z) ∈ Set.range (stackPointsMap i.left))
    (c₀ : RelativeConeEmbeddingChart p) (x₀ : c₀.U) (hz : StackPoints.ofScheme c₀.toSource x₀ = z) :
    ∃ W : RelativeConeEmbeddingChart p,
      IsAffine W.U ∧ IsAffine W.P ∧ z ∈ Set.range (StackPoints.ofScheme W.toSource) ∧
      (∀ (D : Type) [AddCommGroup D] [Module Γ(W.U, ⊤) D] [Module.Finite Γ(W.U, ⊤) D]
          [Module.Projective Γ(W.U, ⊤) D]
          (_ : M.carrier.val.obj (op W.point) ≃ₗ[Γ(W.U, ⊤)] Module.Dual Γ(W.U, ⊤) D),
          ∀ (R : Type) [CommRing R] (k : R ≃+* Γ(W.U, ⊤)),
            let _ := Module.compHom D k.toRingHom
            ∃ n : ℕ, Nonempty (Module.Basis (Fin n) R D)) ∧
      (IsIntegral W.P ∧
      (∃ (C : Scheme.{0}) (k : C ⟶ W.P) (m : StackInGroupoids.Hom (schemeStack C) B'.X),
        IsIntegral C ∧ AlgebraicGeometry.IsClosedImmersion k ∧
        IsTwoCartesian m (schemeStackMap k) j.left W.toTarget) ∧
      ∃ (T : Over (Spec (.of k₀))) (t : StackOver.Hom (schemeOverStack T) Y)
        (U : Scheme.{0}) (k : U ⟶ T.left) (q : StackInGroupoids.Hom (schemeStack U) Y'.X)
        (r : W.P ⟶ T.left),
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          ((schemeStackMap r).vcomp t.left) (W.toTarget.vcomp b.left)) ∧
        IsRepresentableWith (HoldsViaSome @Etale) t.left ∧
        AlgebraicGeometry.IsClosedImmersion k ∧ IsTwoCartesian q (schemeStackMap k) i.left t.left ∧
        ∃ hT : IsAffine T.left, ∃ v : Fin n₀ → Γ(T.left, ⊤),
          k.ker.ideal ⟨⊤, @isAffineOpen_top T.left hT⟩ = Ideal.span (Set.range v)) ∧
      (∃ (n : ℕ) (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
          (s : Fin n → N.carrier.val.obj (op W.point)),
        IsConormalFrame hX hB.1 A P.differential (P.iso.hom ≫ m) N dualIso W w s) ∧
      let Z := (normalSheafChartEtaleObject W).object
      let R := structureSheafCommRing X.toSchPseudofunctor
      ∃ (k : ℕ)
        (ι : Fin k → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ P.zero.over Z))
        (π : Fin k → (P.zero.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z))),
        ∑ i, π i ≫ ι i = 𝟙 _ := by
  have descend (W C : RelativeConeEmbeddingChart p) (θ : W.point ⟶ C.point) (y : W.U) :
      StackPoints.ofScheme W.toSource y = StackPoints.ofScheme C.toSource (θ.base y) := by
    rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj]
    refine Eq.trans ?_ (stackPoints_ofObj_pointTrans C.point.fiber ⟨⟨θ.base⟩⟩ y)
    refine Quot.sound ⟨Spec (W.U.residueField y),
      ⟨W.U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (X.toSchPseudofunctor.map (𝟙 (Spec (W.U.residueField y))).op.toLoc).toFunctor.mapIso
      ((X.toSchPseudofunctor.map (W.U.fromSpecResidueField y).op.toLoc).toFunctor.mapIso
        (asIso θ.fiber))
  obtain ⟨c,θ,_,⟨x,ex⟩,hfree⟩ := exists_chartFrameRefinement hX P c₀ x₀
  have eq : StackPoints.ofScheme c.toSource x = z := by rw [descend c c₀ θ,ex,hz]
  have et : StackPoints.ofScheme c.toTarget (c.i x) = stackPointsMap p z := by
    rw [← eq, stackPointsMap_ofScheme_comp]
    exact (StackPoints.ofScheme_precomp c.toTarget c.i x).symm.trans
      (StackPoints.ofScheme_eq_of_modification c.overTarget.hom.as x)
  have et' : StackPoints.ofScheme (c.toTarget.vcomp b.left) (c.i x) =
      stackPointsMap b.left (stackPointsMap p z) := by rw [← stackPointsMap_ofScheme_comp, et]
  obtain ⟨U,hu,h⟩ := regularSpecialization_freeFrame M c.point x
  obtain ⟨W,ψ,ha,hb,⟨y,ey⟩,hr,hs⟩ := regularSpecialization_pairFrame hY hB hB' i hi b j hj
    hX A P m N dualIso c x U hu (et.symm ▸ hx) (et'.symm ▸ hy) hfree
  exact ⟨W,ha,hb,⟨y,by rw [descend W c ψ,ey,eq]⟩,fun D _ _ _ _ e => (h W.point ψ hr D e).2,hs⟩
end HodgeAtoms.Stack
