module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import StacksFrontier.AlgebraicGeometry.Groupoids.IdealSheafComap

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A presheaf over a scheme whose structure map is representable by closed immersions is a closed
subscheme. -/
theorem exists_scheme_of_presheaf_closedImmersion
    {A : Scheme.{u}ᵒᵖ ⥤ Type u} {T : Scheme.{u}} {φ : A ⟶ yoneda.obj T}
    (hφ : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion φ) :
    ∃ (V : Scheme.{u}) (i : V ⟶ T) (e : yoneda.obj V ≅ A),
      AlgebraicGeometry.IsClosedImmersion i ∧ e.hom ≫ φ = yoneda.map i := by
  let hrep := hφ.rep
  let V := hrep.pullback (𝟙 (yoneda.obj T))
  let i := hrep.snd (𝟙 (yoneda.obj T))
  have hpb := hrep.isPullback (𝟙 (yoneda.obj T))
  have hfist : IsIso (hrep.fst (𝟙 (yoneda.obj T))) := hpb.isIso_fst_of_isIso
  exact ⟨V, i, asIso (hrep.fst (𝟙 (yoneda.obj T))), hφ.property_snd (𝟙 (yoneda.obj T)),
    by rw [asIso_hom, hpb.w, Category.comp_id]⟩

/-- The base change of a closed immersion of stacks to a scheme is a closed subscheme. -/
theorem exists_scheme_closed_chart {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y) (hf : IsClosedImmersion f) {T : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) Y) :
    ∃ (U : Scheme.{u}) (i : U ⟶ T) (j : StackInGroupoids.Hom (schemeStack U) X),
      AlgebraicGeometry.IsClosedImmersion i ∧
        IsTwoCartesian j (schemeStackMap i) f t := by
  obtain ⟨R, hR⟩ := hf.exists_spaceRep T t
  obtain ⟨U, i, e, hi, he⟩ := exists_scheme_of_presheaf_closedImmersion hR
  let i' : U ⟶ T := yoneda.preimage (e.hom ≫ R.toBase)
  let j : StackInGroupoids.Hom (schemeStack U) X :=
    (HodgeAtoms.Stack.ofPresheafHom e.hom :
      (schemeStack U).toSchPseudofunctor ⟶
        CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) ≫
      R.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t
  have hii : i' = i := by
    apply yoneda.map_injective
    calc
      yoneda.map i' = e.hom ≫ R.toBase := yoneda.map_preimage _
      _ = yoneda.map i := he
  have hcart : IsTwoCartesian j (schemeStackMap i) f t := by
    have h := spaceRep_isTwoCartesian f t R e
    change IsTwoCartesian j (schemeStackMap i') f t at h
    rw [hii] at h
    exact h
  exact ⟨U, i, j, hi, hcart⟩

/-- In a 2-Cartesian square an object of the bottom left stack lifts to the top left if and only if its
image lifts to the top right. -/
theorem liftOnFibre {A B C D : StackInGroupoids.{u}}
    {j : StackInGroupoids.Hom A B} {i : StackInGroupoids.Hom A C}
    {w : StackInGroupoids.Hom B D} {t : StackInGroupoids.Hom C D}
    (sq : IsTwoCartesian j i w t) {T : Scheme.{u}ᵒᵖ}
    (z : C.toSchPseudofunctor.obj ⟨T⟩) :
    (∃ a : A.toSchPseudofunctor.obj ⟨T⟩, Nonempty ((i.app ⟨T⟩).toFunctor.obj a ≅ z)) ↔
      ∃ b : B.toSchPseudofunctor.obj ⟨T⟩, Nonempty ((w.app ⟨T⟩).toFunctor.obj b ≅
        (t.app ⟨T⟩).toFunctor.obj z) := by
  obtain ⟨cell, hc⟩ := sq.exists_lift_isEquivalence
  constructor
  · rintro ⟨a, ⟨e⟩⟩
    exact ⟨(j.app ⟨T⟩).toFunctor.obj a, ⟨(Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp cell ⟨T⟩)).app a ≪≫
      (t.app ⟨T⟩).toFunctor.mapIso e⟩⟩
  · rintro ⟨b, ⟨e⟩⟩
    have := hc T
    let E := ((TauCeti.Stack.twoFiberProduct.lift.{u+1,u} w t j i cell).app
      ⟨T⟩).toFunctor.asEquivalence
    let y : TauCeti.Stack.twoFiberProduct.Fiber.{u+1,u} w t T := ⟨b, z, e⟩
    exact ⟨E.inverse.obj y, ⟨(CategoryTheory.Limits.CategoricalPullback.π₂ (w.app ⟨T⟩).toFunctor (t.app ⟨T⟩).toFunctor).mapIso
      (E.counitIso.app y)⟩⟩

/-- In a 2-Cartesian square with left edge a scheme morphism `i`, a morphism factors through `i` if and
only if its image lifts to the top right. -/
theorem chartFactors {A C : Scheme.{u}} {B D : StackInGroupoids.{u}}
    {j : StackInGroupoids.Hom (schemeStack A) B} {i : A ⟶ C}
    {w : StackInGroupoids.Hom B D} {t : StackInGroupoids.Hom (schemeStack C) D}
    (sq : IsTwoCartesian j (schemeStackMap i) w t) {L : Scheme.{u}} (a : L ⟶ C) :
    (∃ f : L ⟶ A, f ≫ i = a) ↔
      ∃ b : B.toSchPseudofunctor.obj ⟨op L⟩, Nonempty ((w.app ⟨op L⟩).toFunctor.obj b ≅
        (t.app ⟨op L⟩).toFunctor.obj ⟨⟨a⟩⟩) := by
  refine Iff.trans ?_ (liftOnFibre sq (T := op L) ⟨⟨a⟩⟩)
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨⟨⟨f⟩⟩, ⟨Iso.refl _⟩⟩
  · rintro ⟨x, ⟨e⟩⟩
    have h := Pseudofunctor.ofPresheaf.eq_of_hom e.hom
    rw [schemeStackMap_def, Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
      (yoneda.map i) (X := op L) x] at h
    exact ⟨x.down.as, h⟩

open CategoryTheory.Limits in
/-- The ideal of the centre on a chart is the inverse image of its ideal on another chart. -/
theorem centreIdeal {W W' Z Z' : StackInGroupoids.{u}}
    {w : StackInGroupoids.Hom W Z} {w' : StackInGroupoids.Hom W' Z'}
    {q : StackInGroupoids.Hom W' W} {p : StackInGroupoids.Hom Z' Z}
    (sq : IsTwoCartesian q w' w p)
    {A A' C C' : Scheme.{u}} {i : A ⟶ C} {i' : A' ⟶ C'}
    [AlgebraicGeometry.IsClosedImmersion i]
    {j : StackInGroupoids.Hom (schemeStack A) W}
    {j' : StackInGroupoids.Hom (schemeStack A') W'}
    {t : StackInGroupoids.Hom (schemeStack C) Z}
    {t' : StackInGroupoids.Hom (schemeStack C') Z'}
    (h : IsTwoCartesian j (schemeStackMap i) w t)
    (h' : IsTwoCartesian j' (schemeStackMap i') w' t')
    (ρ : C' ⟶ C) (δ : @Iso ((schemeStack C').toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (t'.vcomp p) ((schemeStackMap ρ).vcomp t)) :
    i'.ker = i.ker.comap ρ := by
  have fac {L : Scheme.{u}} (a : L ⟶ C') :
      (∃ f : L ⟶ A', f ≫ i' = a) ↔ ∃ g : L ⟶ A, g ≫ i = a ≫ ρ := by
    rw [chartFactors h' a, chartFactors h (a ≫ ρ),
      liftOnFibre sq (T := op L) ((t'.app ⟨op L⟩).toFunctor.obj ⟨⟨a⟩⟩)]
    let e := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp δ ⟨op L⟩)).app ⟨⟨a⟩⟩
    constructor
    · rintro ⟨x, ⟨k⟩⟩
      exact ⟨x, ⟨k ≪≫ e⟩⟩
    · rintro ⟨x, ⟨k⟩⟩
      exact ⟨x, ⟨k ≪≫ e.symm⟩⟩
  rw [← Scheme.IdealSheafData.ker_eq_comap_of_isPullback i (IsPullback.of_hasPullback ρ i)]
  apply le_antisymm
  · obtain ⟨f, hf⟩ := (fac (pullback.fst ρ i)).mpr
      ⟨pullback.snd ρ i, pullback.condition.symm⟩
    exact hf ▸ Scheme.Hom.le_ker_comp f i'
  · obtain ⟨g, hg⟩ := (fac i').mp ⟨𝟙 _, Category.id_comp _⟩
    simpa only [pullback.lift_fst] using
      Scheme.Hom.le_ker_comp (pullback.lift i' g hg.symm) (pullback.fst ρ i)

end HodgeAtoms.Stack
