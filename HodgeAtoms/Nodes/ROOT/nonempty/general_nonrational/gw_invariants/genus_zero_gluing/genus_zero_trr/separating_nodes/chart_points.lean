module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_points
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_chart
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.closed_quotient
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.atlas_local_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import StacksFrontier.AlgebraicGeometry.Picard.TorsionSmoothProjectiveCurve.PicardFunctorPoints
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.EtaleLocalizationStabilizerMembership

/-! # The points of a closed substack that are the singular points of the members of a family -/

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
/-- The object `x` over the scheme `T`, in the total category. -/
local notation "at(" T "," x ")" => CoGrothendieck.mk T x
/-- The value of a map of stacks at an object over `T`. -/
local notation "val(" f "," T "," x ")" =>
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)).obj x

/-- An object isomorphic to the value of a chart at a map of schemes has an arrow over that map to the object that the
chart classifies. -/
theorem exists_schemePointObject_arrow_of_iso {X : StackInGroupoids.{u}} {T C : Scheme.{u}}
    (q : StackInGroupoids.Hom (schemeStack C) X) (o : X.toSchPseudofunctor.obj ⟨op T⟩) (s : T ⟶ C)
    (e : Nonempty (o ≅ val(q,T,⟨⟨s⟩⟩))) :
    ∃ δ : (at(T,o) : CoGrothendieck X.toSchPseudofunctor) ⟶ schemePointObject q, δ.base = s := by
  obtain ⟨e⟩ := e
  let a : (at(T,⟨⟨s⟩⟩) : CoGrothendieck (schemeStack C).toSchPseudofunctor) ⟶ at(C,⟨⟨𝟙 C⟩⟩) :=
    ⟨s, eqToHom (congrArg (fun q : T ⟶ C => (⟨⟨q⟩⟩ : (schemeStack C).toSchPseudofunctor.obj ⟨op T⟩))
      (Category.comp_id s).symm)⟩
  exact ⟨(CoGrothendieck.ι X.toSchPseudofunctor T).map e.hom ≫ (CoGrothendieck.map q).map a, Category.id_comp s⟩

/-- An object with an arrow over a map of schemes to the object that a chart classifies is isomorphic to the value of the
chart at that map. -/
theorem nonempty_iso_of_arrow_schemePointObject {X : StackInGroupoids.{u}} {T C : Scheme.{u}}
    (q : StackInGroupoids.Hom (schemeStack C) X) (o : X.toSchPseudofunctor.obj ⟨op T⟩)
    (δ : (at(T,o) : CoGrothendieck X.toSchPseudofunctor) ⟶ schemePointObject q) :
    Nonempty (o ≅ val(q,T,⟨⟨δ.base⟩⟩)) := by
  obtain ⟨γ, hγ⟩ := exists_schemePointObject_arrow_of_iso q val(q,T,⟨⟨δ.base⟩⟩) δ.base ⟨Iso.refl _⟩
  obtain ⟨η, hη, -⟩ := StackBigFlatSite.factor_over X.toSchPseudofunctor X.isGroupoid δ γ (𝟙 T)
    ((Category.id_comp _).trans hγ)
  obtain ⟨φ, -⟩ := exists_ι_map_of_base_eq_id η hη
  exact ⟨@asIso _ _ _ _ φ ((X.isGroupoid T).all_isIso φ)⟩

/-- **Geometric points lift to an étale chart.** Every object of a stack over an algebraically closed field is a value of
an étale surjective chart. -/
theorem exists_chart_value {X : StackInGroupoids.{u}} {V : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack V) X)
    (et : IsRepresentableWith (HoldsViaSome @Etale) p) (sj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (F : Type u) [Field F] [IsAlgClosed F] (o : X.toSchPseudofunctor.obj ⟨op (Spec (.of F))⟩) :
    ∃ r : Spec (.of F) ⟶ V, Nonempty (o ≅ val(p,(Spec (.of F)),⟨⟨r⟩⟩)) := by
  let W : Scheme.{u} := Spec (.of F)
  let t : StackInGroupoids.Hom (schemeStack W) X := (Pseudofunctor.yonedaPullback.{u + 1} X.toSchPseudofunctor W).obj o
  let η : val(t,W,⟨⟨𝟙 W⟩⟩) ≅ o := (Pseudofunctor.yonedaCounitIso.{u + 1} X.toSchPseudofunctor W).app o
  obtain ⟨V', v, r, _, _, ⟨y, -⟩, ⟨c⟩⟩ := exists_affine_etale_lift_through_atlas p et sj t (IsLocalRing.closedPoint F)
  have : Nonempty V' := ⟨y⟩
  obtain ⟨σ, hσ⟩ := Stacks.PicardFunctor.exists_section_of_isAlgClosed F v
  let j : val(t,W,⟨⟨σ ≫ v⟩⟩) ≅ val(p,W,⟨⟨σ ≫ r⟩⟩) :=
    @asIso _ _ _ _ ((c.hom.as.app ⟨op W⟩).toNatTrans.app ⟨⟨σ⟩⟩) ((X.isGroupoid W).all_isIso _)
  have k : val(t,W,⟨⟨σ ≫ v⟩⟩) = val(t,W,⟨⟨𝟙 W⟩⟩) := congrArg (fun m : W ⟶ W => val(t,W,⟨⟨m⟩⟩)) hσ
  exact ⟨σ ≫ r, ⟨η.symm ≪≫ eqToIso k.symm ≪≫ j⟩⟩

variable {Q U : StackInGroupoids.{u}} {K : CoGrothendieck Q.toSchPseudofunctor ⥤ Scheme.{u}}
  {b : ∀ z, K.obj z ⟶ z.base}
  {h : ∀ {z w : CoGrothendieck Q.toSchPseudofunctor} (f : z ⟶ w), IsPullback (K.map f) (b z) (b w) f.base}
  {π : U.toSchPseudofunctor ⟶ Q.toSchPseudofunctor}

/-- **The points of the singular locus.** Let `U` be the stack of sections of a family over `Q`, let `f : C ⟶ V` be its
chart over an étale surjective chart `V` of `Q`, and let `i : N ⟶ U` have the pull-back `L` to `C`, a closed subscheme
with the singular points of `f` as points. Then an object of `U` over an algebraically closed field comes from `N`
exactly when the point of the member of the family it defines is not smooth. -/
theorem SectionStack.exists_lift_iff_notMem_smoothLocus (A : SectionStack K b h π) {V C L : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack V) Q} {q : StackInGroupoids.Hom (schemeStack C) U} {f : C ⟶ V}
    (sq : IsTwoCartesian q (schemeStackMap f) π p) (fp : LocallyOfFinitePresentation f) [Flat f]
    (et : IsRepresentableWith (HoldsViaSome @Etale) p) (sj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    {N : StackInGroupoids.{u}} {i : StackInGroupoids.Hom N U} {l : L ⟶ C} [AlgebraicGeometry.IsClosedImmersion l]
    {v : StackInGroupoids.Hom (schemeStack L) N} (sq' : IsTwoCartesian v (schemeStackMap l) i q)
    (hl : Set.range l = (f.smoothLocus : Set C)ᶜ) (F : Type u) [Field F] [IsAlgClosed F]
    (o : U.toSchPseudofunctor.obj ⟨op (Spec (.of F))⟩)
    [LocallyOfFinitePresentation (b ((CoGrothendieck.map π).obj at((Spec (.of F)),o)))] (t : Spec (.of F)) :
    (∃ n : N.toSchPseudofunctor.obj ⟨op (Spec (.of F))⟩, Nonempty (val(i,(Spec (.of F)),n) ≅ o)) ↔
      (A.point at((Spec (.of F)),o)).1 t ∉ (b ((CoGrothendieck.map π).obj at((Spec (.of F)),o))).smoothLocus := by
  let W : Scheme.{u} := Spec (.of F)
  obtain ⟨c, rfl, hc⟩ := sq.exists_terminal_arrow
  -- the object has an arrow `δ` to the chart
  obtain ⟨r, hr⟩ := exists_chart_value p et sj F val(π,W,o)
  obtain ⟨γ, -⟩ := exists_schemePointObject_arrow_of_iso p val(π,W,o) r hr
  obtain ⟨δ, -⟩ : ∃ δ : (at(W,o) : CoGrothendieck U.toSchPseudofunctor) ⟶ schemePointObject q,
      (CoGrothendieck.map π).map δ ≫ c = γ := by
    obtain ⟨hc⟩ := hc
    let P := CoGrothendieck.map π
    let γ' : CostructuredArrow P (schemePointObject p) :=
      CostructuredArrow.mk (S := P) (Y := at(W,o)) (show P.obj at(W,o) ⟶ schemePointObject p from γ)
    exact ⟨(hc.from γ').left, CostructuredArrow.w (hc.from γ')⟩
  obtain ⟨j⟩ := nonempty_iso_of_arrow_schemePointObject q o δ
  rw [A.mem_smoothLocus_iff c hc δ t]
  -- both sides say that `δ` maps the point into `L`
  have e := IsTwoCartesian_essImage_iff sq' W ⟨⟨δ.base⟩⟩
  have e' : δ.base t ∉ c.base.smoothLocus ↔ δ.base t ∈ Set.range l := by rw [hl]; rfl
  rw [e']
  constructor
  · rintro ⟨n, ⟨m⟩⟩
    obtain ⟨⟨⟨y⟩⟩, ⟨z⟩⟩ := e.1 ⟨n, ⟨m ≪≫ j⟩⟩
    let y' : W ⟶ L := y
    have z' : y' ≫ l = δ.base := Discrete.eq_of_hom (show Discrete.mk (y' ≫ l) ⟶ Discrete.mk δ.base from z.hom)
    exact ⟨y' t, by rw [← z']; rfl⟩
  · intro m
    obtain ⟨y, hy⟩ := Stacks.AlgebraicGeometry.exists_lift_of_immersion_of_isReduced l δ.base (by
      rintro _ ⟨t', rfl⟩
      rwa [Subsingleton.elim t' t])
    obtain ⟨n, ⟨m⟩⟩ := e.2 ⟨⟨⟨y⟩⟩, ⟨eqToIso (congrArg (fun m : W ⟶ C =>
      (⟨⟨m⟩⟩ : (schemeStack C).toSchPseudofunctor.obj ⟨op W⟩)) hy)⟩⟩
    exact ⟨n, ⟨m ≪≫ j.symm⟩⟩

end HodgeAtoms.Stack
