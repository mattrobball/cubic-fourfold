module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_cell_equations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_pentagon_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.geometric_domain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_equivalence
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "R(" B ")" =>
  (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf B)).obj
set_option quotPrecheck false in
local notation "CG(" a ")" => Pseudofunctor.CoGrothendieck.map a
set_option quotPrecheck false in
local notation "pr(" P ")" => Pseudofunctor.CoGrothendieck.forget P

variable {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom N X) (b : StackInGroupoids.Hom X (schemeStack Base))
    {F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete F.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology F.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((pr(F)).op ⋙ R(Base))}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ F.CoGrothendieck)
    (m : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck)
    (h : m.functor ⋙ CG(totalStackProj P) = CG(π) ⋙ E)

set_option quotPrecheck false in
local notation "nM" => (m.functor ⋙ totalStackComparison P)
variable {π b L E m h} {D : NormalScalarDiagram π b L E m h}

set_option quotPrecheck false in
local notation "A(" T ", " s ")" =>
  (scalarSectionOnTest π b T s ⋙ (D.α.app ⟨op T⟩).toFunctor)

set_option backward.isDefEq.respectTransparency false in
/-- An abstract multiplication comparison equation and vertical naturality for a semigroup-indexed
endofunctor family along a faithful functor into a linear Picard stack imply the action pentagon. -/
theorem normalSmallPentagon_of_abstract
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{1}}
    {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (L : StructureSheafLinearPicardStack J O P)
    {U : Type*} [Category* U]
    {R : Type*} [Semigroup R]
    (nF : U ⥤ P.CoGrothendieck) [nF.Faithful]
    (M : R → U ⥤ U)
    (a : ∀ s t : R, M (s * t) ≅ M t ⋙ M s)
    (r : ∀ z : U, R → O.obj.obj (op (nF.obj z).base))
    (c : ∀ (z : U) (s : R),
      nF.obj ((M s).obj z) ≅
        ⟨(nF.obj z).base, (L.scalar (nF.obj z).base (r z s)).obj (nF.obj z).fiber⟩)
    (hmul : ∀ (z : U) (s t : R),
      let y := nF.obj z
      let zt := (M t).obj z
      let IP := Pseudofunctor.CoGrothendieck.ι P y.base
      let scaled (u : O.obj.obj (op y.base)) : P.CoGrothendieck :=
        ⟨y.base, (L.scalar y.base u).obj y.fiber⟩
      ∃ (hm : r z (s * t) = r z s * r z t)
        (hRes : r zt s = O.obj.map (c z t).hom.base.op (r z s)),
        (c z (s * t)).hom ≫ eqToHom (congrArg scaled hm) ≫
            IP.map ((L.scalarMul y.base (r z s) (r z t)).hom.app y.fiber) =
          nF.map ((a s t).hom.app z) ≫ (c zt s).hom ≫
            normalPicardScaledArrowFrom L (c z t).hom (r z s) (r zt s) hRes)
    (hnat : ∀ (s : R) {x y : U} (f : x ⟶ y),
      ∃ hres : r x s = O.obj.map (nF.map f).base.op (r y s),
        nF.map ((M s).map f) ≫ (c y s).hom =
          (c x s).hom ≫ normalPicardScaledArrowFrom L (nF.map f) (r y s) (r x s) hres) :
    actionFunctorPentagon M a := by
  apply actionFunctorPentagon_intro
  intro r0 s t z
  let z_t := (M t).obj z
  let z_st := (M (s * t)).obj z
  let z_s_t := (M s).obj z_t
  let gst : z_st ⟶ z_s_t := (a s t).hom.app z
  obtain ⟨hm1, hRes1, hE1⟩ := hmul z r0 (s * t)
  obtain ⟨hm3, hRes3, hE3⟩ := hmul z (r0 * s) t
  obtain ⟨hm4, hRes4, hE4⟩ := hmul z_t r0 s
  obtain ⟨hmin, hResin, hEin⟩ := hmul z s t
  obtain ⟨hmrs, _, _⟩ := hmul z r0 s
  obtain ⟨_, hResrt, _⟩ := hmul z r0 t
  obtain ⟨hRes2, hE2⟩ := hnat r0 gst
  have hCast : ∀ (r1 r2 : R) (hr : r1 = r2),
      nF.map (eqToHom (congrArg (fun q => (M q).obj z) hr)) ≫ (c z r2).hom =
      (c z r1).hom ≫ eqToHom (congrArg (fun u =>
        (⟨(nF.obj z).base, (L.scalar (nF.obj z).base u).obj (nF.obj z).fiber⟩ :
          P.CoGrothendieck)) (congrArg (r z) hr)) := by
    intro r1 r2 hr
    cases hr
    simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  exact normalSmallPentagon_linearCancel L nF
    (eqToHom (congrArg (fun q => (M q).obj z) (mul_assoc r0 s t).symm))
    ((a r0 (s * t)).hom.app z)
    ((M r0).map gst)
    ((a (r0 * s) t).hom.app z)
    ((a r0 s).hom.app z_t)
    (nF.map gst)
    (r z r0) (r z s) (r z t) (r z (r0 * s)) (r z (s * t))
    (r z (r0 * (s * t))) (r z ((r0 * s) * t))
    (r z_t r0) (r z_t s) (r z_t (r0 * s))
    (r z_st r0)
    (r z_s_t r0)
    (congrArg (r z) (mul_assoc r0 s t).symm)
    hm1 hm3 hm4 hmin hmrs
    (c z t) (c z (s * t)) (c z_t s)
    (c z (r0 * (s * t))).hom (c z ((r0 * s) * t)).hom
    (c z_st r0).hom (c z_t (r0 * s)).hom (c z_s_t r0)
    hRes1 hRes2 hRes3 hRes4 hResin hResrt
    (hCast (r0 * (s * t)) ((r0 * s) * t) (mul_assoc r0 s t).symm)
    hE1 hE2 hE3 hE4 hEin

set_option backward.isDefEq.respectTransparency false in
/-- Section comparison naturality on a vertical arrow in a single test-scheme fibre. -/
theorem normalSmallPentagon_verticalNatural
    (K : NormalScalarSections D)
    (T : Scheme.{0}) (s : Γ(T, ⊤))
    {x y : N.toSchPseudofunctor.obj ⟨op T⟩} (f : x ⟶ y) :
    let I := Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor T
    ∃ hres : D.s ⟨T, x⟩ s =
        (⟨(pr(F)).op ⋙ R(Base), hR⟩ : Sheaf J CommRingCat.{1}).obj.map
          ((nM).map (I.map f)).base.op (D.s ⟨T, y⟩ s),
      (nM).map (I.map ((A(T, s)).map f)) ≫ (K.c ⟨T, y⟩ s).hom =
        (K.c ⟨T, x⟩ s).hom ≫
          normalPicardScaledArrowFrom L ((nM).map (I.map f))
            (D.s ⟨T, y⟩ s) (D.s ⟨T, x⟩ s) hres := by
  intro I
  refine ⟨D.res (I.map f) s, ?_⟩
  have hnn := K.natural (x := ⟨T, x⟩) (y := ⟨T, y⟩) (I.map f) s
  have hv : (show CG(D.α).obj ⟨T, (scalarSectionOnTest π b T ((I.map f).base.appTop s)).obj x⟩ ⟶
      CG(D.α).obj ⟨T, (scalarSectionOnTest π b T s).obj y⟩ from
      ⟨(I.map f).base,
        (A(T, (I.map f).base.appTop s)).map (I.map f).fiber ≫
          scalarActionPullbackAt π b D.α (I.map f).base s
            (scalarSectionRestrictionIso X N π b (I.map f).base s) y⟩) =
      I.map ((A(T, s)).map f) := by
    let J0 := Pseudofunctor.CoGrothendieck.ι (actionDomain X N π b) T
    let σ := scalarSectionOnTest π b T s
    let p := TauCeti.Stack.twoFiberProduct.snd.{1,0}
      (TauCeti.Stack.twoFiberProduct.snd.{1,0}
        (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) b) π
    obtain ⟨k, hk, hα⟩ := normalSmallSectionArrow π b D.α (I.map f) s
    have he : k = J0.map (σ.map f) := by
      apply (actionDomain_coordinates π b).1.map_injective
      exact hk.trans (coGrothendieck_map_ι_map p T (σ.map f)).symm
    refine hα.symm.trans ?_
    rw [he]
    exact coGrothendieck_map_ι_map D.α T (σ.map f)
  exact (congrArg (fun k => (nM).map k ≫ (K.c ⟨T, y⟩ s).hom) hv.symm).trans hnn

set_option backward.isDefEq.respectTransparency false in
/-- An abstract `normalSmallMulEquation` together with vertical naturality along a faithful
functor into a linear Picard stack implies `coherentAssocPentagon`. -/
theorem normalSmallPentagon_from_eq
    {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    {π : StackInGroupoids.Hom N X} {b : StackInGroupoids.Hom X (schemeStack Base)}
    {α : actionDomain X N π b ⟶ N.toSchPseudofunctor}
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{1}}
    {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (L : StructureSheafLinearPicardStack J O P)
    (nF : N.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck) [nF.Faithful]
    (r : ∀ z : N.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) → O.obj.obj (op (nF.obj z).base))
    (c : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      let y := nF.obj z
      nF.obj ⟨z.base, (scalarSectionOnTest π b z.base s ⋙ (α.app ⟨op z.base⟩).toFunctor).obj z.fiber⟩ ≅
        ⟨y.base, (L.scalar y.base (r z s)).obj y.fiber⟩)
    (a : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)),
      (scalarSectionOnTest π b T (s * t) ⋙ (α.app ⟨op T⟩).toFunctor) ≅
        (scalarSectionOnTest π b T t ⋙ (α.app ⟨op T⟩).toFunctor) ⋙
          (scalarSectionOnTest π b T s ⋙ (α.app ⟨op T⟩).toFunctor))
    (ha : normalSmallMulEquation (π := π) (b := b) (α := α) L nF r c a)
    (hnat : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤))
      {x y : N.toSchPseudofunctor.obj ⟨op T⟩} (f : x ⟶ y),
      let I := Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor T
      ∃ hres : r ⟨T, x⟩ s = O.obj.map (nF.map (I.map f)).base.op (r ⟨T, y⟩ s),
        nF.map (I.map ((scalarSectionOnTest π b T s ⋙ (α.app ⟨op T⟩).toFunctor).map f)) ≫
            (c ⟨T, y⟩ s).hom =
          (c ⟨T, x⟩ s).hom ≫
            normalPicardScaledArrowFrom L (nF.map (I.map f)) (r ⟨T, y⟩ s) (r ⟨T, x⟩ s) hres) :
    coherentAssocPentagon X N π b α a := by
  intro T
  let I := Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor T
  have : I.Faithful :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful (F := N.toSchPseudofunctor) T
  have : (I ⋙ nF).Faithful := inferInstance
  exact normalSmallPentagon_of_abstract L (I ⋙ nF)
    (fun s => scalarSectionOnTest π b T s ⋙ (α.app ⟨op T⟩).toFunctor) (a T)
    (fun z s => r ⟨T, z⟩ s)
    (fun z s => c ⟨T, z⟩ s)
    (fun z s t => ha.formula ⟨T, z⟩ s t)
    (hnat T)

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication isomorphisms satisfying the linear comparison equation obey the action pentagon. -/
theorem normalSmallPentagon
    (K : NormalScalarSections D)
    (hE : E.FullyFaithful)
    (ht : E ⋙ pr(F) ⋙ Over.forget Base = pr(X.toSchPseudofunctor))
    (a : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)), A(T, s * t) ≅ A(T, t) ⋙ A(T, s))
    (ha : normalSmallMulEquation (π := π) (b := b) (α := D.α) L nM
        (fun z r => D.s z r) (fun z r => K.c z r) a) :
    coherentAssocPentagon X N π b D.α a := by
  have : (totalStackComparison P).IsEquivalence := totalStackComparison_isEquivalence P
  have : (nM).Faithful := inferInstance
  exact normalSmallPentagon_from_eq L nM (fun z r => D.s z r) (fun z r => K.c z r) a ha
    (normalSmallPentagon_verticalNatural K)

end HodgeAtoms.Stack
