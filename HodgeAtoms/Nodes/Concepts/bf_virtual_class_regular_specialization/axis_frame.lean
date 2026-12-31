module

import HodgeAtoms.Nodes.def.chow.stack_regular_closed_immersion_codimension.api
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_specialization
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.transported_cone

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.atlas_orders

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_frames
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.change_flat

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.normalized_point
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.length_boundary
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_criteria
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cartesian_frame
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.point_frame
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_cover
import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.def.stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open _root_.AlgebraicGeometry HodgeAtoms.Chow.FirstChernCapCommute
open IntegralSubstack Order Opposite

open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

set_option backward.isDefEq.respectTransparency false in
/-- At a point of the base-changed bundle choose a good lower frame and a compatible upper chart. -/
theorem regularSpecialization_axisFrame
    {K : Type} [Field K]
    {X B T' T : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ c : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hT' : IsSeparatedDMFiniteType T')
    (hT : IsSeparatedDMFiniteType T) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (t : StackOver.Hom B T) (i : StackOver.Hom T' T)
    (hi : IsStackRegularClosedImmersionOfCodimension c i.left)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
    (hB' : SmoothAlgebraicStackOfDimension (StackOver.twoFibreProduct t i) (b - (c : ℤ)))
    (p' : StackOver.Hom
      (StackOver.twoFibreProduct (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t)
        i)
      (StackOver.twoFibreProduct t i))
    (e : ((StackOver.twoFibreProductFst (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i).left ≫
        p.left : (StackOver.twoFibreProduct (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i).X.toSchPseudofunctor ⟶
        B.X.toSchPseudofunctor) ≅
      p'.left ≫ (StackOver.twoFibreProductFst t i).left)
    (cartesian : IsObstructionBaseChangeSquare p p'
      (StackOver.twoFibreProductFst (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i)
      (StackOver.twoFibreProductFst t i) e) :
    let test : StackOver.Hom X T := @CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t
    let X' := StackOver.twoFibreProduct test i
    let B' := StackOver.twoFibreProduct t i
    let g : StackOver.Hom X' X := StackOver.twoFibreProductFst test i
    let j : StackOver.Hom B' B := StackOver.twoFibreProductFst t i
    let _hX' : IsSeparatedDMFiniteType X' := twoFibreProduct_dmFiniteType hT' hT hX i test
    let S : Scheme.{0} := Spec (CommRingCat.of K)
    let V : StackOver S := ⟨hE.V₁.total, hE.V₁.proj.vcomp X.toBase⟩
    let hV := (hE.bundle_geometry hX hB p E).1
    let π : StackOver.Hom V X := Over.homMk hE.V₁.proj rfl
    let testV : StackOver.Hom V T := @CategoryStruct.comp _ _ V.toOver X.toOver T.toOver π test
    let P := StackOver.twoFibreProduct testV i
    let _hP := twoFibreProduct_dmFiniteType hT' hT hV i testV
    let a := b + (r₀ : ℤ) - r₁
    let _d := a + (r₁ : ℤ)
    let _k := (b - (c : ℤ)) + r₀ - r₁
    ∀ (Q : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution))
    (b₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale hE.M₁) ≅ Q.neg.dual),
      let split := fun (X : StackInGroupoids.{0}) (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (Y : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) =>
        let R := structureSheafCommRing X.toSchPseudofunctor
        ∃ (k : ℕ)
          (ι : Fin k → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ Y.over Z))
          (π : Fin k → (Y.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z))),
          ∑ i, π i ≫ ι i = 𝟙 _
      let Good := fun (W : RelativeConeEmbeddingChart p.left) (n : ℕ)
        (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
        (s : Fin n → hE.M₁.carrier.val.obj (op W.point)) =>
        IsConormalFrame hX.1 hB.1 E.presentation Q.differential (Q.iso.hom ≫ E.morphism) hE.M₁ b₁ W w s ∧
        IsAffine W.U ∧ IsAffine W.P ∧
        split X.X (normalSheafChartEtaleObject W).object Q.zero
      ∀ (_hGood : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
        ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
          ∃ W n w s, Good W n w s ∧ Nonempty (restrictPoint x f ⟶ W.point)) (z : StackPoints P.X),
      let η := stackPointsMap hE.V₁.proj (stackPointsMap (StackOver.twoFibreProductFst testV i).left z)
    ∃ W : RelativeConeEmbeddingChart p.left,
      IsAffine W.U ∧ IsAffine W.P ∧ η ∈ Set.range (StackPoints.ofScheme W.toSource) ∧
      (∀ (D : Type) [AddCommGroup D] [Module Γ(W.U, ⊤) D] [Module.Finite Γ(W.U, ⊤) D]
          [Module.Projective Γ(W.U, ⊤) D]
          (_ : hE.M₀.carrier.val.obj (op W.point) ≃ₗ[Γ(W.U, ⊤)] Module.Dual Γ(W.U, ⊤) D),
          ∀ (R : Type) [CommRing R] (k : R ≃+* Γ(W.U, ⊤)),
            let _ := Module.compHom D k.toRingHom
            ∃ n : ℕ, Nonempty (Module.Basis (Fin n) R D)) ∧
      (IsIntegral W.P ∧
      (∃ (C : RelativeConeEmbeddingChart p'.left)
        (sq : RelativeChartSquare (g := g.left) (i := j.left) e W C (fun _ => True)),
        IsIntegral C.P ∧ AlgebraicGeometry.IsClosedImmersion sq.r ∧
        IsTwoCartesian C.toTarget (schemeStackMap sq.r) j.left W.toTarget) ∧
      ∃ (T₀ : Over (Spec (.of K))) (t₀ : StackOver.Hom (schemeOverStack T₀) T)
        (U : Scheme.{0}) (k : U ⟶ T₀.left) (q : StackInGroupoids.Hom (schemeStack U) T'.X)
        (r : W.P ⟶ T₀.left),
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          ((schemeStackMap r).vcomp t₀.left) (W.toTarget.vcomp t.left)) ∧
        IsRepresentableWith (HoldsViaSome @Etale) t₀.left ∧
        AlgebraicGeometry.IsClosedImmersion k ∧ IsTwoCartesian q (schemeStackMap k) i.left t₀.left ∧
        ∃ hT : IsAffine T₀.left, ∃ v : Fin c → Γ(T₀.left, ⊤),
          k.ker.ideal ⟨⊤, @isAffineOpen_top T₀.left hT⟩ = Ideal.span (Set.range v)) ∧
      ∃ n w s, Good W n w s := by
  intro test X' B' g j hX' S V hV π testV P hP a d k Q b₁ split Good hGood z η
  have hj := isClosedImmersion_twoFibreProductFst i t ((isStackRegularClosedImmersionOfCodimension_iff c i.left).mp hi).1
  have hy : stackPointsMap t.left (stackPointsMap p.left η) ∈ Set.range (stackPointsMap i.left) := by
    have sq : IsTwoCartesian (StackOver.twoFibreProductFst testV i).left
        (StackOver.twoFibreProductSnd testV i).left testV.left i.left :=
      stackTwoFibreProductCartesianCell_isTwoCartesian testV.left i.left
    have hh := (stackPointsMap_mem_range_iff_of_isTwoCartesian _ _ _ _ sq _).mpr ⟨z,rfl⟩
    change stackPointsMap (hE.V₁.proj.vcomp (p.left.vcomp t.left)) _ ∈ _ at hh
    rw [stackPointsMap_vcomp_apply, stackPointsMap_vcomp_apply] at hh
    exact hh
  have hx : stackPointsMap p.left η ∈ Set.range (stackPointsMap j.left) :=
    (stackPointsMap_mem_range_iff_of_isTwoCartesian j.left (StackOver.twoFibreProductSnd t i).left
      t.left i.left (stackTwoFibreProductCartesianCell_isTwoCartesian t.left i.left) _).mp hy
  obtain ⟨c₀,_,_,_,_,x₀,hz⟩ := regularSpecialization_initialChart
    (p := p.left) (M₁ := hE.M₁) Good hGood η
  obtain ⟨W,hU,hA,hm,hf,⟨hI,⟨D,r,m,hD,hr,ht⟩,htgt⟩,⟨n,w,s,hw⟩,hs⟩ :=
    regularSpecialization_pointFrame hT hB hB' i hi t j hj hX.1 E.presentation Q E.morphism
      hE.M₁ b₁ hE.M₀ η hx hy c₀ x₀ hz
  obtain ⟨sq,ha,hfst,hsnd,_⟩ := cartesian
  have hc : IsTwoCartesian g.left p'.left p.left j.left := ⟨sq,ha,hfst,hsnd⟩
  obtain ⟨C,σ,ht',_,hC,hσ⟩ := regularSpecialization_cartesianFrame e hj (isTwoCartesian_swap hc)
    W r m ht (fun D r => IsIntegral D ∧ AlgebraicGeometry.IsClosedImmersion r) ⟨hD,hr⟩
  exact ⟨W,hU,hA,hm,hf,⟨hI,⟨C,σ,hC,hσ,ht'⟩,htgt⟩,n,w,s,hw,hU,hA,hs⟩

end HodgeAtoms.Stack
