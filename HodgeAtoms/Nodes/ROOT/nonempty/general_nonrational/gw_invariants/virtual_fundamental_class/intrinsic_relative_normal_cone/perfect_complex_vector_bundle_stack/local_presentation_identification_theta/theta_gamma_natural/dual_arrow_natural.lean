module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_generic.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.pre_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.dual_two_term_natural.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.transpose_double_internal_natural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.functor_map_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.square_comp

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

/-- The signed sheaf dual arrow isomorphism, unpacked on morphisms into the two-term
identification followed by the transposition of the differential. -/
theorem sheafCochainDualArrowIso_hom_eq
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) (a : Arrow (SheafOfModules.{u} (ringCatSheaf R)))
    (hP : ∀ i : ℤ, i ≠ -1 → i ≠ 0 →
      IsZero (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).obj a).X i)) :
    (sheafCochainDualArrowIso R a hP).hom =
      (sheafCochainDualTwoTermIso R
          ((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).obj a) hP).hom ≫
        (cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map
          (transposeDoubleArrowIso
            ((MonoidalClosed.internalHom.flip).obj (SheafOfModules.unit (ringCatSheaf R))) a).hom := by
  rw [sheafCochainDualArrowIso_def R a hP]
  exact Iso.trans_hom _ _

/-- The explicit arrow morphism in the two-term sheaf dual identification agrees with the
precomposition arrow morphism of the transpose. -/
theorem sheafCochainDualArrowIsoNatural_preArrow_lit
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) {a a' : Arrow (SheafOfModules.{u} (ringCatSheaf R))}
    (s : a ⟶ a') :
    Arrow.homMk
      (f := Arrow.mk ((MonoidalClosed.pre
        (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).obj a').d (-1) 0)).app
          (SheafOfModules.unit (ringCatSheaf R))))
      (g := Arrow.mk ((MonoidalClosed.pre
        (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).obj a).d (-1) 0)).app
          (SheafOfModules.unit (ringCatSheaf R))))
      ((MonoidalClosed.pre
        (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).map s).f 0)).app
          (SheafOfModules.unit (ringCatSheaf R)))
      ((MonoidalClosed.pre
        (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).map s).f (-1))).app
          (SheafOfModules.unit (ringCatSheaf R)))
      (by
        have h := congrArg (fun t => MonoidalClosed.pre t)
          (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).map s).comm (-1) 0)
        simp only [MonoidalClosed.pre_map] at h
        exact congrArg (fun τ => τ.app (SheafOfModules.unit (ringCatSheaf R))) h.symm) =
    preArrow (Arrow.homMk
      (f := Arrow.mk (((cochainDoubleFunctor
        (SheafOfModules.{u} (ringCatSheaf R)) (-1)).obj a).d (-1) 0))
      (g := Arrow.mk (((cochainDoubleFunctor
        (SheafOfModules.{u} (ringCatSheaf R)) (-1)).obj a').d (-1) 0))
      (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).map s).f (-1))
      (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).map s).f 0)
      (((cochainDoubleFunctor
        (SheafOfModules.{u} (ringCatSheaf R)) (-1)).map s).comm (-1) 0)) := by
  apply Arrow.hom_ext
  · simp only [preArrow_left, Arrow.homMk_left, Arrow.homMk_right]
    rfl
  · simp only [preArrow_right, Arrow.homMk_left, Arrow.homMk_right]
    rfl

/-- Naturality of the transposition step in the two-term sheaf dual identification. -/
theorem sheafCochainDualArrowIsoNatural_h2pre
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) {a a' : Arrow (SheafOfModules.{u} (ringCatSheaf R))}
    (s : a ⟶ a') :
    (cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map
        (preArrow (Arrow.homMk
          (f := Arrow.mk (((cochainDoubleFunctor
            (SheafOfModules.{u} (ringCatSheaf R)) (-1)).obj a).d (-1) 0))
          (g := Arrow.mk (((cochainDoubleFunctor
            (SheafOfModules.{u} (ringCatSheaf R)) (-1)).obj a').d (-1) 0))
          (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).map s).f (-1))
          (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).map s).f 0)
          (((cochainDoubleFunctor
            (SheafOfModules.{u} (ringCatSheaf R)) (-1)).map s).comm (-1) 0))) ≫
      (cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map
        (transposeDoubleArrowIso ((MonoidalClosed.internalHom.flip).obj
          (SheafOfModules.unit (ringCatSheaf R))) a).hom =
    (cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map
        (transposeDoubleArrowIso ((MonoidalClosed.internalHom.flip).obj
          (SheafOfModules.unit (ringCatSheaf R))) a').hom ≫
      (cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map (preArrow s) :=
  functor_map_square _
    (transposeDoubleArrowIsoNatural_preArrow (a := a) (a' := a') s)

/-- The two naturality squares for the two-term identification and the transposition
compose to the naturality square of their composite. -/
theorem sheafCochainDualArrowIsoNatural_sq
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) {a a' : Arrow (SheafOfModules.{u} (ringCatSheaf R))}
    (s : a ⟶ a')
    (hP : ∀ i : ℤ, i ≠ -1 → i ≠ 0 →
      IsZero (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).obj a).X i))
    (hP' : ∀ i : ℤ, i ≠ -1 → i ≠ 0 →
      IsZero (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).obj a').X i)) :
    (sheafCochainDual R).map
        (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).map s).op) ≫
        (sheafCochainDualTwoTermIso R
          ((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).obj a) hP).hom ≫
        (cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map
          (transposeDoubleArrowIso ((MonoidalClosed.internalHom.flip).obj
            (SheafOfModules.unit (ringCatSheaf R))) a).hom =
      ((sheafCochainDualTwoTermIso R
          ((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).obj a') hP').hom ≫
        (cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map
          (transposeDoubleArrowIso ((MonoidalClosed.internalHom.flip).obj
            (SheafOfModules.unit (ringCatSheaf R))) a').hom) ≫
      (cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map (preArrow s) := by
  have hpre := sheafCochainDualArrowIsoNatural_preArrow_lit R s
  have h1 := sheafCochainDualTwoTermIsoNatural R
    (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).map s)) hP hP'
  have h2pre := sheafCochainDualArrowIsoNatural_h2pre R s
  let Q0 := cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0
  let C := Q0.map (transposeDoubleArrowIso
    ((MonoidalClosed.internalHom.flip).obj (SheafOfModules.unit (ringCatSheaf R))) a).hom
  let C' := Q0.map (transposeDoubleArrowIso
    ((MonoidalClosed.internalHom.flip).obj (SheafOfModules.unit (ringCatSheaf R))) a').hom
  let D := Q0.map (preArrow s)
  have hX := congrArg (fun f => Q0.map f) hpre
  have h2 := (congrArg (fun u => u ≫ C) hX).trans h2pre
  exact commutingSquareComp h1 h2

/-- Naturality of the signed sheaf dual arrow isomorphism in the arrow. -/
theorem sheafCochainDualArrowIsoNatural
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) {a a' : Arrow (SheafOfModules.{u} (ringCatSheaf R))}
    (s : a ⟶ a')
    (hP : ∀ i : ℤ, i ≠ -1 → i ≠ 0 →
      IsZero (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).obj a).X i))
    (hP' : ∀ i : ℤ, i ≠ -1 → i ≠ 0 →
      IsZero (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).obj a').X i)) :
    (sheafCochainDual R).map
        (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).map s).op) ≫
        (sheafCochainDualArrowIso R a hP).hom =
      (sheafCochainDualArrowIso R a' hP').hom ≫
        (cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map (preArrow s) := by
  have hdefa := sheafCochainDualArrowIso_hom_eq R a hP
  have hdefa' := sheafCochainDualArrowIso_hom_eq R a' hP'
  have hsq := sheafCochainDualArrowIsoNatural_sq R s hP hP'
  exact (congrArg (fun u =>
      (sheafCochainDual R).map
        (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).map s).op) ≫ u)
      hdefa).trans
    (hsq.trans (congrArg (fun u => u ≫
      (cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map (preArrow s))
      hdefa'.symm))

end HodgeAtoms
