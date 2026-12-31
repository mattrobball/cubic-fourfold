module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.section_pair_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site
public import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.splitTorusOver_equalizer
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_squares_cartesian
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_chart_lifts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.chart_lift_rigidity
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.section_pair_square.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition

/-!
# Section pairs compared at points

Section pairs are equal when their 2-isomorphisms differ at every point by a morphism of points of the
chart. Over a product with a split torus the unit section suffices.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

attribute [local instance] CategoryTheory.uliftCategory

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The 2-isomorphism of an equality of maps of stacks is, at a point, the equality of the values. -/
theorem eqToIso_cell_app {A B : StackInGroupoids.{u}} {a b : StackInGroupoids.Hom A B} (h : a = b)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : A.toSchPseudofunctor.obj T) :
    ((@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ h).hom.as.app T).toNatTrans.app k =
      eqToHom (congrArg (fun c : StackInGroupoids.Hom A B => (c.app T).toFunctor.obj k) h) := by
  subst h
  rfl

/-- Two morphisms between the same points of an algebraic space are equal. -/
theorem hom_ofAlgSpace_eq {A : AlgSpace.{u}} {T : LocallyDiscrete Scheme.{u}ᵒᵖ}
    {k l : (ofAlgSpace A).toSchPseudofunctor.obj T} (d d' : k ⟶ l) : d = d' := by
  cases d; cases d'; rfl

/-- Two section pairs are equal when at every point their 2-isomorphisms differ by a morphism of
points of the chart. -/
theorem sectionPair_ext_of_points {X X' : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (s t : (sectionPairPresheaf g V hX hX').obj (op W))
    (h : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : (ofAlgSpace W.V).toSchPseudofunctor.obj T),
      ∃ d : ((ofPresheafHom s.1.hom).app T).toFunctor.obj k ⟶
          ((ofPresheafHom t.1.hom).app T).toFunctor.obj k,
        (s.2.hom.as.app T).toNatTrans.app k =
          (V.v.app T).toFunctor.map d ≫ (t.2.hom.as.app T).toNatTrans.app k) : s = t := by
  obtain ⟨φ, η⟩ := s
  obtain ⟨ψ, κ⟩ := t
  have hφ : φ = ψ := by
    apply InducedCategory.hom_ext
    ext T k
    obtain ⟨d, -⟩ := h ⟨T⟩ (ULift.up (Discrete.mk k))
    exact Discrete.eq_of_hom d
  subst hφ
  congr 1
  apply strongTrans_iso_ext
  intro T k
  obtain ⟨d, hd⟩ := h T k
  have h1 : d = 𝟙 _ := hom_ofAlgSpace_eq _ _
  refine hd.trans ?_
  rw [h1]
  exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)

/-- Section pairs along the sides of a square match exactly when at every point the two composites
differ by a morphism of points of the chart. -/
theorem isSectionPairSquare_iff_points {F X F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c : Cell(F', X; g.vcomp i, i'.vcomp f))
    {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    {V' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor}
    {W : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor}
    (σ : (sectionPairPresheaf i V hX hF).obj (op U))
    (τ : (sectionPairPresheaf g U hF hF').obj (op W))
    (σ' : (sectionPairPresheaf f V hX hX').obj (op V'))
    (τ' : (sectionPairPresheaf i' V' hX' hF').obj (op W)) :
    IsSectionPairSquare hF hX hF' hX' i f g i' c σ τ σ' τ' ↔
      ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : (ofAlgSpace W.V).toSchPseudofunctor.obj T),
        ∃ d : ((ofPresheafHom σ.1.hom).app T).toFunctor.obj
              (((ofPresheafHom τ.1.hom).app T).toFunctor.obj k) ⟶
            ((ofPresheafHom σ'.1.hom).app T).toFunctor.obj
              (((ofPresheafHom τ'.1.hom).app T).toFunctor.obj k),
          ((σ.2.hom.as.app T).toNatTrans.app (((ofPresheafHom τ.1.hom).app T).toFunctor.obj k) ≫
              (i.app T).toFunctor.map ((τ.2.hom.as.app T).toNatTrans.app k)) ≫
              (c.hom.as.app T).toNatTrans.app ((W.v.app T).toFunctor.obj k) =
            (V.v.app T).toFunctor.map d ≫
              (σ'.2.hom.as.app T).toNatTrans.app (((ofPresheafHom τ'.1.hom).app T).toFunctor.obj k) ≫
                (f.app T).toFunctor.map ((τ'.2.hom.as.app T).toNatTrans.app k) := by
  have hl : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : (ofAlgSpace W.V).toSchPseudofunctor.obj T),
      (((etaleCompositeSectionPair i g hX hF hF' V U W σ τ).2 ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W.v c).hom.as.app T).toNatTrans.app k =
      ((σ.2.hom.as.app T).toNatTrans.app (((ofPresheafHom τ.1.hom).app T).toFunctor.obj k) ≫
        (i.app T).toFunctor.map ((τ.2.hom.as.app T).toNatTrans.app k)) ≫
        (c.hom.as.app T).toNatTrans.app ((W.v.app T).toFunctor.obj k) := fun T k =>
    congrArg (· ≫ (c.hom.as.app T).toNatTrans.app ((W.v.app T).toFunctor.obj k))
      (etaleCompositeSectionPair_snd_app i g hX hF hF' V U W σ τ T k)
  have hr := etaleCompositeSectionPair_snd_app f i' hX hX' hF' V V' W σ' τ'
  rw [isSectionPairSquare_iff]
  constructor
  · intro h T k
    have key : ∀ s t : (sectionPairPresheaf (i'.vcomp f) V hX hF').obj (op W), s = t →
        ∃ d : ((ofPresheafHom s.1.hom).app T).toFunctor.obj k ⟶
            ((ofPresheafHom t.1.hom).app T).toFunctor.obj k,
          (s.2.hom.as.app T).toNatTrans.app k =
            (V.v.app T).toFunctor.map d ≫ (t.2.hom.as.app T).toNatTrans.app k := by
      rintro s _ rfl
      exact ⟨𝟙 _, ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
        (Category.id_comp _)).symm⟩
    obtain ⟨d, hd⟩ := key _ _ h
    exact ⟨d, (hl T k).symm.trans (hd.trans (congrArg (_ ≫ ·) (hr T k)))⟩
  · intro h
    apply sectionPair_ext_of_points
    intro T k
    obtain ⟨d, hd⟩ := h T k
    exact ⟨d, (hl T k).trans (hd.trans (congrArg (_ ≫ ·) (hr T k).symm))⟩

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- Morphisms of points of the scheme of a chart are the same as morphisms of points of the chart. -/
private theorem exists_chart_hom_iff {X : StackInGroupoids.{u}}
    (V : SchemeChartEtaleObjectData X.toSchPseudofunctor) {T : Scheme.{u}ᵒᵖ}
    {p₁ p₂ : (schemeStack V.U).toSchPseudofunctor.obj ⟨T⟩} {z : X.toSchPseudofunctor.obj ⟨T⟩}
    (a : (V.toX.app ⟨T⟩).toFunctor.obj p₁ ⟶ z) (b : (V.toX.app ⟨T⟩).toFunctor.obj p₂ ⟶ z) :
    (∃ d : p₁ ⟶ p₂, a = (V.toX.app ⟨T⟩).toFunctor.map d ≫ b) ↔
      ∃ d : ((ofPresheafHom V.chart.inv.hom).app ⟨T⟩).toFunctor.obj p₁ ⟶
          ((ofPresheafHom V.chart.inv.hom).app ⟨T⟩).toFunctor.obj p₂,
        a = (V.object.v.app ⟨T⟩).toFunctor.map d ≫ b := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨((ofPresheafHom V.chart.inv.hom).app ⟨T⟩).toFunctor.map d, hd⟩
  · rintro ⟨d, hd⟩
    have h : ∀ y : (AlgSpace.ofScheme.obj V.U).obj.obj T,
        V.chart.hom.hom.app T (V.chart.inv.hom.app T y) = y := fun y =>
      congrArg (fun k : AlgSpace.ofScheme.obj V.U ⟶ AlgSpace.ofScheme.obj V.U => k.hom.app T y)
        V.chart.inv_hom_id
    have hp : p₁ = p₂ := ULift.ext (Discrete.ext ((h p₁.down.as).symm.trans
      ((congrArg (V.chart.hom.hom.app T) (Discrete.eq_of_hom d)).trans (h p₂.down.as))))
    refine ⟨eqToHom hp, hd.trans (congrArg (· ≫ b) ?_)⟩
    exact congrArg (V.object.v.app ⟨T⟩).toFunctor.map (hom_ofAlgSpace_eq d
      (((ofPresheafHom V.chart.inv.hom).app ⟨T⟩).toFunctor.map (eqToHom hp)))

/-- The map of a chart to the stack, read on the scheme of the chart. -/
theorem vcomp_chart_inv {X : StackInGroupoids.{u}} {P : Scheme.{u}}
    (V : SchemeChartEtaleObjectData X.toSchPseudofunctor) (w : P ⟶ V.U) :
    (ofPresheafHom (yoneda.map w)).vcomp V.toX =
      (ofPresheafHom (AlgSpace.ofScheme.map w ≫ V.chart.inv).hom).vcomp V.object.v :=
  (strongTrans_vcomp_assoc _ _ _).symm.trans
    (congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k V.object.v)
      (by apply strongTrans_eq_of_pt; intro _ _; rfl))

/-- Let `x` be an affine étale chart of a separated Deligne-Mumford stack, let `G` be a split torus and
let `f₁` and `f₂` be the maps `w₁` and `w₂` followed by `x`. If two 2-isomorphisms from `f₁` and `f₂` to
one map on `G ×_S U` differ on the unit section by a morphism of points of the chart, then they do so
everywhere. -/
private theorem chartLift_values_of_unit {S : Scheme.{u}} {G : Grp (Over S)}
    (hG : IsSplitTorusOver G) {X : FppfSliceStack S} (hX : IsDeligneMumford (OnBase X).X)
    (hsep : dmFiniteTypeProperStacks.IsSeparatedStack (OnBase X)) {W : Scheme.{u}} (hW : IsAffine W)
    (x : StackInGroupoids.Hom (schemeStack W) (OnBase X).X)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x) (U : Over S)
    (z : StackInGroupoids.Hom (schemeStack (pullback G.X.hom U.hom)) (OnBase X).X)
    {w₁ w₂ : pullback G.X.hom U.hom ⟶ W}
    {f₁ f₂ : StackInGroupoids.Hom (schemeStack (pullback G.X.hom U.hom)) (OnBase X).X}
    (h₁ : (ofPresheafHom (yoneda.map w₁)).vcomp x = f₁)
    (h₂ : (ofPresheafHom (yoneda.map w₂)).vcomp x = f₂)
    (c₁ : Cell(schemeStack (pullback G.X.hom U.hom), (OnBase X).X; f₁, z))
    (c₂ : Cell(schemeStack (pullback G.X.hom U.hom), (OnBase X).X; f₂, z))
    (e : U.left ⟶ pullback G.X.hom U.hom)
    (he₁ : e ≫ pullback.fst _ _ = U.hom ≫ (MonObj.one (X := G.X)).left)
    (he₂ : e ≫ pullback.snd _ _ = 𝟙 U.left)
    (y₁ : (x.app ⟨op U.left⟩).toFunctor.obj
        (((ofPresheafHom (yoneda.map w₁)).app ⟨op U.left⟩).toFunctor.obj (ULift.up (Discrete.mk e))) ⟶
      (z.app ⟨op U.left⟩).toFunctor.obj (ULift.up (Discrete.mk e)))
    (y₂ : (x.app ⟨op U.left⟩).toFunctor.obj
        (((ofPresheafHom (yoneda.map w₂)).app ⟨op U.left⟩).toFunctor.obj (ULift.up (Discrete.mk e))) ⟶
      (z.app ⟨op U.left⟩).toFunctor.obj (ULift.up (Discrete.mk e)))
    (hy₁ : HEq y₁ ((c₁.hom.as.app ⟨op U.left⟩).toNatTrans.app (ULift.up (Discrete.mk e))))
    (hy₂ : HEq y₂ ((c₂.hom.as.app ⟨op U.left⟩).toNatTrans.app (ULift.up (Discrete.mk e))))
    (hunit : ∃ d : ((ofPresheafHom (yoneda.map w₁)).app ⟨op U.left⟩).toFunctor.obj
          (ULift.up (Discrete.mk e)) ⟶
        ((ofPresheafHom (yoneda.map w₂)).app ⟨op U.left⟩).toFunctor.obj (ULift.up (Discrete.mk e)),
      y₁ = (x.app ⟨op U.left⟩).toFunctor.map d ≫ y₂)
    {Y : Scheme.{u}} (k : Y ⟶ pullback G.X.hom U.hom)
    (v₁ : (x.app ⟨op Y⟩).toFunctor.obj
        (((ofPresheafHom (yoneda.map w₁)).app ⟨op Y⟩).toFunctor.obj (ULift.up (Discrete.mk k))) ⟶
      (z.app ⟨op Y⟩).toFunctor.obj (ULift.up (Discrete.mk k)))
    (v₂ : (x.app ⟨op Y⟩).toFunctor.obj
        (((ofPresheafHom (yoneda.map w₂)).app ⟨op Y⟩).toFunctor.obj (ULift.up (Discrete.mk k))) ⟶
      (z.app ⟨op Y⟩).toFunctor.obj (ULift.up (Discrete.mk k)))
    (hv₁ : HEq v₁ ((c₁.hom.as.app ⟨op Y⟩).toNatTrans.app (ULift.up (Discrete.mk k))))
    (hv₂ : HEq v₂ ((c₂.hom.as.app ⟨op Y⟩).toNatTrans.app (ULift.up (Discrete.mk k)))) :
    ∃ d : ((ofPresheafHom (yoneda.map w₁)).app ⟨op Y⟩).toFunctor.obj (ULift.up (Discrete.mk k)) ⟶
        ((ofPresheafHom (yoneda.map w₂)).app ⟨op Y⟩).toFunctor.obj (ULift.up (Discrete.mk k)),
      v₁ = (x.app ⟨op Y⟩).toFunctor.map d ≫ v₂ := by
  subst h₁ h₂
  have hy₁' := eq_of_heq hy₁
  have hy₂' := eq_of_heq hy₂
  have hv₁' := eq_of_heq hv₁
  have hv₂' := eq_of_heq hv₂
  subst hy₁' hy₂' hv₁' hv₂'
  exact chartLift_eq_of_unit hG hX hsep hW x hx U z c₁ c₂ e he₁ he₂ hunit k

/-- Let `V` be an affine chart of a separated Deligne-Mumford stack `X` and let `G` be a split torus.
Section pairs over `V` on a chart with scheme `G ×_S U` are equal when they agree on the unit
section. -/
theorem sectionPair_ext_of_unit {S : Scheme.{u}} {G : Grp (Over S)} (hG : IsSplitTorusOver G)
    {X : FppfSliceStack S} {X' : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' (OnBase X).X)
    (hX : IsDeligneMumford (OnBase X).X) (hX' : IsDeligneMumford X')
    (hsep : dmFiniteTypeProperStacks.IsSeparatedStack (OnBase X))
    (V : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor) (hV : IsAffine V.U)
    (U : Over S)
    (L : StackInGroupoids.Hom (schemeStack (pullback G.X.hom U.hom)) X')
    (hL : IsRepresentableWith (HoldsViaSome @Etale) L)
    (s t : (sectionPairPresheaf g V.object hX hX').obj
      (op ⟨AlgSpace.ofScheme.obj (pullback G.X.hom U.hom), L, hL⟩))
    {w₁ w₂ : pullback G.X.hom U.hom ⟶ V.U}
    (hs : s.1 = AlgSpace.ofScheme.map w₁ ≫ V.chart.inv)
    (ht : t.1 = AlgSpace.ofScheme.map w₂ ≫ V.chart.inv)
    (e : U.left ⟶ pullback G.X.hom U.hom)
    (he₁ : e ≫ pullback.fst _ _ = U.hom ≫ (MonObj.one (X := G.X)).left)
    (he₂ : e ≫ pullback.snd _ _ = 𝟙 U.left)
    (hunit : ∃ d : ((ofPresheafHom s.1.hom).app ⟨op U.left⟩).toFunctor.obj
          (ULift.up (Discrete.mk e)) ⟶
        ((ofPresheafHom t.1.hom).app ⟨op U.left⟩).toFunctor.obj (ULift.up (Discrete.mk e)),
      (s.2.hom.as.app ⟨op U.left⟩).toNatTrans.app (ULift.up (Discrete.mk e)) =
        (V.object.v.app ⟨op U.left⟩).toFunctor.map d ≫
          (t.2.hom.as.app ⟨op U.left⟩).toNatTrans.app (ULift.up (Discrete.mk e))) : s = t := by
  obtain ⟨φ, η⟩ := s
  obtain ⟨ψ, κ⟩ := t
  dsimp only at hs ht
  subst hs ht
  apply sectionPair_ext_of_points
  rintro ⟨⟨T⟩⟩ ⟨⟨k⟩⟩
  have h := chartLift_values_of_unit hG hX hsep hV V.toX (chartTargetToX_isRepresentableEtale V) U
    (L.vcomp g) (vcomp_chart_inv V w₁) (vcomp_chart_inv V w₂) η κ e he₁ he₂
    ((η.hom.as.app ⟨op U.left⟩).toNatTrans.app (ULift.up (Discrete.mk e)))
    ((κ.hom.as.app ⟨op U.left⟩).toNatTrans.app (ULift.up (Discrete.mk e))) HEq.rfl HEq.rfl
    ((exists_chart_hom_iff V _ _).mpr hunit) k
    ((η.hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk k)))
    ((κ.hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk k))) HEq.rfl HEq.rfl
  exact (exists_chart_hom_iff V _ _).mp h

end HodgeAtoms
