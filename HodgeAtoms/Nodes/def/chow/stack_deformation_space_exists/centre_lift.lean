module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.closed_substack_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.obj_data.atlas_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.descent

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A closed immersion of schemes through which an étale cover of its target factors has a
section. -/
private theorem exists_section_of_etale_cover {U S E : Scheme.{u}} (i : U ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion i] (e : E ⟶ S) [Etale e] [Surjective e]
    (f : E ⟶ U) (hf : f ≫ i = e) : ∃ g : S ⟶ U, g ≫ i = 𝟙 S := by
  obtain ⟨W, hW⟩ := closedSubstack_of_isClosedImmersion i
  let R : Scheme.Cover.{u, u} Scheme.etalePrecoverage S :=
    Scheme.Cover.mkOfCovers PUnit.{u + 1} (fun _ => E) (fun _ => e)
      (fun x => by obtain ⟨y, hy⟩ := Scheme.Hom.surjective e x; exact ⟨PUnit.unit, y, hy⟩)
      (fun _ => inferInstance)
  refine (hW S (𝟙 S)).1
    ((IntrinsicConeDescent.ClosedSubstack.prop_iff_of_etaleCover W R ⟨⟨𝟙 S⟩⟩).2 fun a => ?_)
  exact (hW E (e ≫ 𝟙 S)).2 ⟨f, by rw [hf, Category.comp_id]⟩

/-- An object of `Z` that lifts to a closed substack `W` after an étale cover lifts to `W`. -/
theorem exists_lift_of_etale_cover {W Z : StackInGroupoids.{u}} (w : StackInGroupoids.Hom W Z)
    (hw : IsClosedImmersion w) {S E : Scheme.{u}} (z : Z.toSchPseudofunctor.obj ⟨op S⟩) (e : E ⟶ S)
    [Etale e] [Surjective e]
    (h : ∃ y : W.toSchPseudofunctor.obj ⟨op E⟩, Nonempty ((w.app ⟨op E⟩).toFunctor.obj y ≅
      (Z.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj z)) :
    ∃ y : W.toSchPseudofunctor.obj ⟨op S⟩, Nonempty ((w.app ⟨op S⟩).toFunctor.obj y ≅ z) := by
  let τ : StackInGroupoids.Hom (schemeStack S) Z := pointTrans Z.toSchPseudofunctor S z
  obtain ⟨U, i, j, hi, sq⟩ := exists_scheme_closed_chart w hw τ
  obtain ⟨f, hf⟩ := (chartFactors sq e).2 h
  obtain ⟨y, ⟨k⟩⟩ := (chartFactors sq (𝟙 S)).1 (exists_section_of_etale_cover i e f hf)
  exact ⟨y, ⟨k ≪≫ (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId ⟨op S⟩)).app z⟩⟩

/-- Let `W ⟶ Z` be a closed immersion with chart `i : U ⟶ T` over `t : h_T ⟶ Z`, let `a : h_P ⟶ D` be
an étale atlas and `π : D ⟶ Z` a morphism which on the atlas is given by `q : P ⟶ T`. If all lifts of
an object `x` of `D` to `P` are taken by `q` into `U`, then the image of `x` in `Z` lifts to `W`. -/
theorem exists_centre_lift {B : Scheme.{u}} {W Z : StackInGroupoids.{u}}
    {w : StackInGroupoids.Hom W Z} (hw : IsClosedImmersion w) {U T P : Scheme.{u}} {i : U ⟶ T}
    {j : StackInGroupoids.Hom (schemeStack U) W} {t : StackInGroupoids.Hom (schemeStack T) Z}
    (h : IsTwoCartesian j (schemeStackMap i) w t) (D : StackOver B)
    (a : StackInGroupoids.Hom (schemeStack P) D.X)
    (haE : IsRepresentableWith (HoldsViaSome @Etale) a)
    (haS : IsRepresentableWith (HoldsViaSome @Surjective) a)
    (π : StackInGroupoids.Hom D.X Z) (q : P ⟶ T)
    (c : @Iso ((schemeStack P).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (a.vcomp π) ((schemeStackMap q).vcomp t))
    {S : Scheme.{u}} (x : D.X.toSchPseudofunctor.obj ⟨op S⟩)
    (hx : ∀ {E : Scheme.{u}} (e : E ⟶ S) (s : E ⟶ P),
      Nonempty ((a.app ⟨op E⟩).toFunctor.obj ⟨⟨s⟩⟩ ≅
        (D.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) → ∃ f : E ⟶ U, f ≫ i = s ≫ q) :
    ∃ y : W.toSchPseudofunctor.obj ⟨op S⟩,
      Nonempty ((w.app ⟨op S⟩).toFunctor.obj y ≅ (π.app ⟨op S⟩).toFunctor.obj x) := by
  have hsm : IsRepresentableWith (HoldsViaSome @Smooth) a := by
    obtain ⟨h₁, h₂, h₃⟩ := haE
    refine ⟨h₁, h₂, fun T t => ?_⟩
    obtain ⟨R, ρ, hρ⟩ := h₃ T t
    have := hρ
    exact ⟨R, ρ, inferInstance⟩
  let A : SmoothAtlas D.X.toSchPseudofunctor := ⟨P, a, hsm, haS⟩
  obtain ⟨E, e, s, ε, he, hs⟩ := StacksBridge.atlasLift_exists (𝒳 := D) A x
  obtain ⟨y, ⟨k⟩⟩ := (chartFactors h (s ≫ q)).1 (hx e s ⟨ε⟩)
  let n := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c ⟨op E⟩)
  let m := Cat.Hom.toNatIso (π.naturality e.op.toLoc)
  exact exists_lift_of_etale_cover w hw _ e ⟨y, ⟨k ≪≫ (n.app ⟨⟨s⟩⟩).symm ≪≫
    (π.app ⟨op E⟩).toFunctor.mapIso ε ≪≫ m.app x⟩⟩

end HodgeAtoms.Stack
