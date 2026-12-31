module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalChartRefinement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareLineGluing.chartOverlapBase
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.stack_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts.atlas_lifts
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.fibrewise_equiv.comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.atlas_local_lift
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => modulePullback _ _ m
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Uniqueness of sections into a nodal scheme chart's curve scheme: if two morphisms
`c₁, c₂ : S₀ ⟶ U.curve` have equal compositions with `U.family` and a 2-isomorphism `δ`
between their compositions with `U.toCurve` that is compatible with `U.cartesian` at all
test points `t : T ⟶ S₀`, then `c₁ = c₂` and `δ` is the corresponding equality 2-cell. -/
theorem nodalChart_section_unique_of_coherence {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} (U : NodalSchemeChart f) (S₀ : Scheme.{u})
    (c₁ c₂ : S₀ ⟶ U.curve) (hc_fam : c₁ ≫ U.family = c₂ ≫ U.family)
    (δ : Cell(schemeStack S₀, X; (schemeStackMap c₁).vcomp U.toCurve,
      (schemeStackMap c₂).vcomp U.toCurve))
    (hcoh : ∀ (T : Scheme.{u}) (t : T ⟶ S₀),
      (f.app ⟨op T⟩).toFunctor.map
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp δ ⟨op T⟩)).app
            (ULift.up (Discrete.mk t))).hom ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (cartesianSquareCell U.cartesian)
          ⟨op T⟩)).app (ULift.up (Discrete.mk (t ≫ c₂)))).hom =
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (cartesianSquareCell U.cartesian)
        ⟨op T⟩)).app (ULift.up (Discrete.mk (t ≫ c₁)))).hom ≫
      (U.toBase.app ⟨op T⟩).toFunctor.map
        (eqToHom (congrArg (fun g : T ⟶ U.base => ULift.up (Discrete.mk g))
          (show (t ≫ c₁) ≫ U.family = (t ≫ c₂) ≫ U.family by
            rw [Category.assoc, hc_fam, Category.assoc])))) :
    ∃ hc : c₁ = c₂,
      δ = @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
        (congrArg (fun g : S₀ ⟶ U.curve => (schemeStackMap g).vcomp U.toCurve) hc) := by
  let cU := cartesianSquareCell U.cartesian
  have hcU_eq : U.cartesian.comm = cU := (cartesianSquareCell_eq_comm U.cartesian).symm
  let ΦU (T : Scheme.{u}) :=
    (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (f.app ⟨op T⟩).toFunctor (U.toBase.app ⟨op T⟩).toFunctor
      ((schemeStack U.curve).toSchPseudofunctor.obj ⟨op T⟩)).obj
      ⟨(U.toCurve.app ⟨op T⟩).toFunctor,
        ((schemeStackMap U.family).app ⟨op T⟩).toFunctor,
        Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cU ⟨op T⟩)⟩
  have hEq (T : Scheme.{u}) : (ΦU T).IsEquivalence :=
    isEquivalence_of_twoCartesianSquareAt cU U.cartesian hcU_eq (op T)
  have hc : c₁ = c₂ := by
    letI := hEq S₀
    let f_pb : (ΦU S₀).obj (ULift.up (Discrete.mk (𝟙 S₀ ≫ c₁))) ⟶
        (ΦU S₀).obj (ULift.up (Discrete.mk (𝟙 S₀ ≫ c₂))) :=
      { fst := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp δ ⟨op S₀⟩)).app
          (ULift.up (Discrete.mk (𝟙 S₀)))).hom
        snd := eqToHom (congrArg (fun g : S₀ ⟶ U.base => ULift.up (Discrete.mk g))
          (show (𝟙 S₀ ≫ c₁) ≫ U.family = (𝟙 S₀ ≫ c₂) ≫ U.family by
            rw [Category.assoc, hc_fam, Category.assoc]))
        w := hcoh S₀ (𝟙 S₀) }
    have h1 : 𝟙 S₀ ≫ c₁ = 𝟙 S₀ ≫ c₂ := hom_eq (yoneda.obj U.curve) ((ΦU S₀).preimage f_pb)
    simpa only [Category.id_comp] using h1
  refine ⟨hc, ?_⟩
  subst hc
  rw [eqToIso_refl]
  apply Iso.ext
  ext ⟨⟨T⟩⟩ ⟨⟨t⟩⟩
  letI := hEq T
  have ht := hcoh T t
  let f_pb : (ΦU T).obj (ULift.up (Discrete.mk (t ≫ c₁))) ⟶
      (ΦU T).obj (ULift.up (Discrete.mk (t ≫ c₁))) :=
    { fst := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp δ ⟨op T⟩)).app
        (ULift.up (Discrete.mk t))).hom
      snd := 𝟙 _
      w := by
        rw [eqToHom_refl] at ht
        exact ht }
  have hpre : (ΦU T).preimage f_pb = 𝟙 (ULift.up (Discrete.mk (t ≫ c₁))) := Discrete.hom_eq
  have hmap : (ΦU T).map ((ΦU T).preimage f_pb) = f_pb := (ΦU T).map_preimage f_pb
  rw [hpre, CategoryTheory.Functor.map_id] at hmap
  have hfst := congrArg CategoricalPullback.Hom.fst hmap.symm
  dsimp only [f_pb] at hfst
  rw [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom] at hfst
  exact hfst

private theorem etaleModuleTwoIso_symm_hom_eq {A B : StackInGroupoids.{u}}
    (hA : IsDeligneMumford A) (hB : IsDeligneMumford B)
    {m₁ m₂ : StackInGroupoids.Hom B A} (δ : Cell(B, A; m₁, m₂)) :
    (etaleModuleTwoIso δ.symm hA hB).hom = (etaleModuleTwoIso δ hA hB).inv := by
  have h1 : etaleModuleTwoIso (δ ≪≫ δ.symm) hA hB =
      etaleModuleTwoIso δ hA hB ≪≫ etaleModuleTwoIso δ.symm hA hB := by
    rw [etaleModuleTwoIso_eq, etaleModuleTwoIso_eq, etaleModuleTwoIso_eq,
      etaleRingedToposTwoCellIso_trans]
    exact Sheaf.modulePullback_coherence.2.1
      (etaleRingedToposTwoCellIso hA hB δ) (etaleRingedToposTwoCellIso hA hB δ.symm)
  rw [Iso.self_symm_id, etaleModuleTwoIso_refl] at h1
  have h2 : (etaleModuleTwoIso δ hA hB).hom ≫ (etaleModuleTwoIso δ.symm hA hB).hom = 𝟙 _ := by
    have h3 := congrArg Iso.hom h1.symm
    simpa only [Iso.trans_hom, Iso.refl_hom] using h3
  exact (cancel_epi (etaleModuleTwoIso δ hA hB).hom).mp (h2.trans (Iso.hom_inv_id _).symm)

private theorem etaleModuleTriangle_paste_inv {X Y Z W : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (w : StackInGroupoids.Hom Y X)
    (m : StackInGroupoids.Hom Z Y)
    {g : StackInGroupoids.Hom Z X} (l : Cell(Z, X; g, m.vcomp w))
    (t : StackInGroupoids.Hom W Z)
    {m' : StackInGroupoids.Hom W Y} (μ : Cell(W, Y; m', t.vcomp m))
    {g' : StackInGroupoids.Hom W X}
    (θ : Cell(W, X; g', t.vcomp g))
    (l' : Cell(W, X; g', m'.vcomp w))
    (h : l' ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) μ w ≪≫
        Pseudofunctor.StrongTrans.associator t m w =
      θ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t l)
    (N : Mod[X]) :
    (((etaleModuleCompIso w m' hX hY hW).symm ≪≫ etaleModuleTwoIso l'.symm hX hW).inv.app N) ≫
      (((etaleModuleCompIso m t hY hZ hW).symm ≪≫ etaleModuleTwoIso μ.symm hY hW).inv.app
        ((P(E[w, hX, hY])).obj N)) =
    (((etaleModuleCompIso g t hX hZ hW).symm ≪≫ etaleModuleTwoIso θ.symm hX hW).inv.app N) ≫
      (P(E[t, hZ, hW])).map
        (((etaleModuleCompIso w m hX hY hZ).symm ≪≫ etaleModuleTwoIso l.symm hX hZ).inv.app N) := by
  have hpaste := HodgeAtoms.Stack.etalePullbackCell_paste hX hY hZ hW
    w m l t μ θ l' h N
  rw [HodgeAtoms.Stack.etalePullbackCell_hom_app, HodgeAtoms.Stack.etalePullbackCell_hom_app,
    HodgeAtoms.Stack.etalePullbackCell_hom_app, HodgeAtoms.Stack.etalePullbackCell_hom_app] at hpaste
  dsimp only [HodgeAtoms.Stack.etalePullback] at hpaste
  unfold HodgeAtoms.dmModulePullback at hpaste
  rw [HodgeAtoms.etalePullbackTwoIso_eq, HodgeAtoms.etalePullbackTwoIso_eq,
    HodgeAtoms.etalePullbackTwoIso_eq, HodgeAtoms.etalePullbackTwoIso_eq,
    ← etaleModuleTwoIso_eq, ← etaleModuleTwoIso_eq, ← etaleModuleTwoIso_eq,
    ← etaleModuleTwoIso_eq] at hpaste
  have hinv : ∀ {A B : StackInGroupoids.{u}} (hA : IsDeligneMumford A)
      (hB : IsDeligneMumford B) {f₁ f₂ : StackInGroupoids.Hom B A}
      (δ : Cell(B, A; f₁, f₂)),
      (etaleModuleTwoIso δ.symm hA hB).inv = (etaleModuleTwoIso δ hA hB).hom := by
    intro A B hA hB f₁ f₂ δ
    have hs := etaleModuleTwoIso_symm_hom_eq hA hB δ
    exact (cancel_mono (etaleModuleTwoIso δ.symm hA hB).hom).mp
      ((Iso.inv_hom_id _).trans (by rw [hs, Iso.hom_inv_id]))
  simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, hinv]
  exact hpaste

/-- Pasting compatibility for conjugating a morphism of pulled-back modules along two
composable factorizations of stack morphisms. -/
theorem etaleModuleTriangle_paste_eq
    {X Y Z W : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (w : StackInGroupoids.Hom Y X)
    (m : StackInGroupoids.Hom Z Y)
    {g : StackInGroupoids.Hom Z X} (l : Cell(Z, X; g, m.vcomp w))
    (t : StackInGroupoids.Hom W Z)
    {m' : StackInGroupoids.Hom W Y} (μ : Cell(W, Y; m', t.vcomp m))
    {g' : StackInGroupoids.Hom W X}
    (θ : Cell(W, X; g', t.vcomp g))
    (l' : Cell(W, X; g', m'.vcomp w))
    (h : l' ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) μ w ≪≫
        Pseudofunctor.StrongTrans.associator t m w =
      θ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t l)
    {L M : Mod[X]}
    (ψ : (P(E[w, hX, hY])).obj L ⟶ (P(E[w, hX, hY])).obj M) :
    let tri_l' := (etaleModuleCompIso w m' hX hY hW).symm ≪≫ etaleModuleTwoIso l'.symm hX hW
    let tri_l := (etaleModuleCompIso w m hX hY hZ).symm ≪≫ etaleModuleTwoIso l.symm hX hZ
    let tri_θ := (etaleModuleCompIso g t hX hZ hW).symm ≪≫ etaleModuleTwoIso θ.symm hX hW
    tri_l'.inv.app L ≫ (P(E[m', hY, hW])).map ψ ≫ tri_l'.hom.app M =
      tri_θ.inv.app L ≫
        (P(E[t, hZ, hW])).map (tri_l.inv.app L ≫ (P(E[m, hY, hZ])).map ψ ≫ tri_l.hom.app M) ≫
        tri_θ.hom.app M := by
  intro tri_l' tri_l tri_θ
  let tri_μ := (etaleModuleCompIso m t hY hZ hW).symm ≪≫ etaleModuleTwoIso μ.symm hY hW
  have hL := etaleModuleTriangle_paste_inv hX hY hZ hW w m l t μ θ l' h L
  have hM := etaleModuleTriangle_paste_inv hX hY hZ hW w m l t μ θ l' h M
  have hM_hom : tri_μ.hom.app ((P(E[w, hX, hY])).obj M) ≫ tri_l'.hom.app M =
      (P(E[t, hZ, hW])).map (tri_l.hom.app M) ≫ tri_θ.hom.app M := by
    apply (cancel_epi (tri_l'.inv.app M ≫ tri_μ.inv.app ((P(E[w, hX, hY])).obj M))).mp
    calc
      (tri_l'.inv.app M ≫ tri_μ.inv.app ((P(E[w, hX, hY])).obj M)) ≫
          tri_μ.hom.app ((P(E[w, hX, hY])).obj M) ≫ tri_l'.hom.app M
        = 𝟙 _ := by
          rw [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
      _ = (tri_θ.inv.app M ≫ (P(E[t, hZ, hW])).map (tri_l.inv.app M)) ≫
          (P(E[t, hZ, hW])).map (tri_l.hom.app M) ≫ tri_θ.hom.app M := by
          rw [Category.assoc, ← CategoryTheory.Functor.map_comp_assoc,
            Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
            Iso.inv_hom_id_app]
      _ = (tri_l'.inv.app M ≫ tri_μ.inv.app ((P(E[w, hX, hY])).obj M)) ≫
          (P(E[t, hZ, hW])).map (tri_l.hom.app M) ≫ tri_θ.hom.app M := by
          rw [hM]
  have hnat : (P(E[m', hY, hW])).map ψ ≫ tri_μ.inv.app ((P(E[w, hX, hY])).obj M) =
      tri_μ.inv.app ((P(E[w, hX, hY])).obj L) ≫
        (P(E[t, hZ, hW])).map ((P(E[m, hY, hZ])).map ψ) :=
    tri_μ.inv.naturality ψ
  calc
    tri_l'.inv.app L ≫ (P(E[m', hY, hW])).map ψ ≫ tri_l'.hom.app M
      = tri_l'.inv.app L ≫ (P(E[m', hY, hW])).map ψ ≫
          (tri_μ.inv.app ((P(E[w, hX, hY])).obj M) ≫ tri_μ.hom.app ((P(E[w, hX, hY])).obj M)) ≫
          tri_l'.hom.app M := by rw [Iso.inv_hom_id_app, Category.id_comp]
    _ = (tri_l'.inv.app L ≫ tri_μ.inv.app ((P(E[w, hX, hY])).obj L)) ≫
          (P(E[t, hZ, hW])).map ((P(E[m, hY, hZ])).map ψ) ≫
          (tri_μ.hom.app ((P(E[w, hX, hY])).obj M) ≫ tri_l'.hom.app M) := by
        simp only [Category.assoc]
        rw [reassoc_of% hnat]
    _ = (tri_θ.inv.app L ≫ (P(E[t, hZ, hW])).map (tri_l.inv.app L)) ≫
          (P(E[t, hZ, hW])).map ((P(E[m, hY, hZ])).map ψ) ≫
          ((P(E[t, hZ, hW])).map (tri_l.hom.app M) ≫ tri_θ.hom.app M) := by
        rw [hL, hM_hom]
    _ = _ := by
        simp only [Category.assoc, CategoryTheory.Functor.map_comp]

/-- Refining an étale scheme atlas of `T` by affine nodal scheme charts of `p : Y ⟶ T` yields
a family of affine nodal scheme charts whose curve maps form a covering family of `Y_et`. -/
theorem nodalChart_curve_atlas_cover {Y T : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom Y T} (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hp : hasAffineNodalSchemeCharts p) :
    ∃ (A : Scheme.{u}) (aT : StackInGroupoids.Hom (schemeStack A) T)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) aT)
      (_ : IsRepresentableWith (HoldsViaSome @Surjective) aT)
      (V : A → NodalSchemeChart p) (r : ∀ x : A, (V x).base ⟶ A)
      (_ : ∀ x : A, IsAffine (V x).base) (_ : ∀ x : A, Etale (r x))
      (_ : ∀ x : A, ∃ y : (V x).base, r x y = x)
      (_ : ∀ x : A, Nonempty (Cell(schemeStack (V x).base, T; (schemeStackMap (r x)).vcomp aT,
        (V x).toBase)))
      (_ : ∀ x : A, IsRepresentableWith (HoldsViaSome @Etale) (V x).toBase)
      (hvCurve : ∀ x : A, IsRepresentableWith (HoldsViaSome @Etale) (V x).toCurve),
      (etaleTopology Y.toSchPseudofunctor).CoversTop
        (fun x : ULift.{u + 1} A =>
          ⟨AlgSpace.ofScheme.obj (V x.down).curve, (V x.down).toCurve, hvCurve x.down⟩) := by
  classical
  obtain ⟨A, aT, haEt, haSurj⟩ := hT.exists_etale_atlas
  have hchart (x : A) := (hasAffineNodalSchemeCharts_iff p).mp hp A aT x
  let V : A → NodalSchemeChart p := fun x => (hchart x).choose
  let r : ∀ x : A, (V x).base ⟶ A := fun x => (hchart x).choose_spec.choose
  have hAff : ∀ x : A, IsAffine (V x).base := fun x => (hchart x).choose_spec.choose_spec.1
  have hrEt : ∀ x : A, Etale (r x) := fun x => (hchart x).choose_spec.choose_spec.2.1
  have hry : ∀ x : A, ∃ y : (V x).base, r x y = x :=
    fun x => (hchart x).choose_spec.choose_spec.2.2.1
  have hcell : ∀ x : A,
      Nonempty (Cell(schemeStack (V x).base, T; (schemeStackMap (r x)).vcomp aT, (V x).toBase)) :=
    fun x => (hchart x).choose_spec.choose_spec.2.2.2
  have hvBase : ∀ x : A, IsRepresentableWith (HoldsViaSome @Etale) (V x).toBase := by
    intro x
    haveI : Etale (r x) := hrEt x
    have hcomp : IsRepresentableWith (HoldsViaSome @Etale) ((schemeStackMap (r x)).vcomp aT) := by
      rw [HodgeAtoms.schemeStackMap_def]
      exact HodgeAtoms.Stack.isRepresentableWith_etale_ofPresheafHom_vcomp (r x) aT haEt
    obtain ⟨e⟩ := hcell x
    exact HodgeAtoms.Stack.isRepresentableWith_of_iso e hcomp
  have hvCurve : ∀ x : A, IsRepresentableWith (HoldsViaSome @Etale) (V x).toCurve := by
    intro x
    have hCart : IsTwoCartesian (V x).toCurve (schemeStackMap (V x).family) p (V x).toBase :=
      ⟨(V x).cartesian.square, (V x).cartesian.apex_eq,
        (V x).cartesian.fst_heq, (V x).cartesian.snd_heq⟩
    exact HodgeAtoms.Stack.isRepresentableWith_fst_of_isTwoCartesian hCart (hvBase x)
  have hjoint : ∀ (S : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack S) Y) (s : S),
      ∃ (x : A) (R : SpaceRep (V x).toCurve t) (y : Points R.space),
        Points.map R.toBase y = schemePoint S s := by
    intro S t s
    let tT : StackInGroupoids.Hom (schemeStack S) T := t.vcomp p
    obtain ⟨W₀, w, u, _, _, ⟨z, hz⟩, ⟨eW⟩⟩ :=
      HodgeAtoms.Stack.exists_affine_etale_lift_through_atlas aT haEt haSurj tT s
    let x : A := u z
    obtain ⟨y₀, hy₀⟩ := hry x
    obtain ⟨eU⟩ := hcell x
    obtain ⟨R, _⟩ := (hvCurve x).2.2 S t
    obtain ⟨q, -, hq₂⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback y₀ z hy₀
    let P : Scheme.{u} := pullback (r x) u
    let kB : P ⟶ (V x).base := pullback.fst (r x) u
    let p₂ : P ⟶ W₀ := pullback.snd (r x) u
    let l : P ⟶ S := p₂ ≫ w
    let θ₁ : ((V x).toBase.app ⟨op P⟩).toFunctor.obj (ULift.up (Discrete.mk kB)) ≅
        (aT.app ⟨op P⟩).toFunctor.obj (ULift.up (Discrete.mk (kB ≫ r x))) :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eU.symm ⟨op P⟩)).app
        (ULift.up (Discrete.mk kB))
    let θ₂ : (aT.app ⟨op P⟩).toFunctor.obj (ULift.up (Discrete.mk (kB ≫ r x))) ≅
        (aT.app ⟨op P⟩).toFunctor.obj (ULift.up (Discrete.mk (p₂ ≫ u))) :=
      eqToIso (congrArg
        (fun m : P ⟶ A => (aT.app ⟨op P⟩).toFunctor.obj (ULift.up (Discrete.mk m)))
        pullback.condition)
    let θ₃ : (aT.app ⟨op P⟩).toFunctor.obj (ULift.up (Discrete.mk (p₂ ≫ u))) ≅
        (tT.app ⟨op P⟩).toFunctor.obj (ULift.up (Discrete.mk l)) :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eW.symm ⟨op P⟩)).app
        (ULift.up (Discrete.mk p₂))
    let cVx := cartesianSquareCell (V x).cartesian
    have hcVx_eq : (V x).cartesian.comm = cVx := (cartesianSquareCell_eq_comm (V x).cartesian).symm
    let ΦVx :=
      (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (p.app ⟨op P⟩).toFunctor ((V x).toBase.app ⟨op P⟩).toFunctor
        ((schemeStack (V x).curve).toSchPseudofunctor.obj ⟨op P⟩)).obj
        ⟨((V x).toCurve.app ⟨op P⟩).toFunctor,
          ((schemeStackMap (V x).family).app ⟨op P⟩).toFunctor,
          Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cVx ⟨op P⟩)⟩
    letI : ΦVx.IsEquivalence :=
      isEquivalence_of_twoCartesianSquareAt cVx (V x).cartesian hcVx_eq (op P)
    let pbObj : CategoricalPullback (p.app ⟨op P⟩).toFunctor ((V x).toBase.app ⟨op P⟩).toFunctor :=
      ⟨(t.app ⟨op P⟩).toFunctor.obj (ULift.up (Discrete.mk l)),
        ULift.up (Discrete.mk kB), (θ₁ ≪≫ θ₂ ≪≫ θ₃).symm⟩
    let kC : P ⟶ (V x).curve := (ΦVx.objPreimage pbObj).down.as
    let eObj : ΦVx.obj (ULift.up (Discrete.mk kC)) ≅ pbObj := ΦVx.objObjPreimageIso pbObj
    let η : ((V x).toCurve.app ⟨op P⟩).toFunctor.obj (ULift.up (Discrete.mk kC)) ≅
        (t.app ⟨op P⟩).toFunctor.obj (ULift.up (Discrete.mk l)) :=
      (CategoricalPullback.π₁ _ _).mapIso eObj
    obtain ⟨m, -, hmBase⟩ := R.exists_map_of_iso kC l η
    refine ⟨x, R, Points.map m (schemePoint P q), ?_⟩
    rw [← pointsMap_comp, hmBase, schemePoint_map]
    change schemePoint S (w (pullback.snd (r x) u q)) = schemePoint S s
    rw [hq₂, hz]
  have hcov_u : (etaleTopology Y.toSchPseudofunctor).CoversTop
      (fun x : A => ⟨AlgSpace.ofScheme.obj (V x).curve, (V x).toCurve, hvCurve x⟩) :=
    jointEtaleCharts_coversTop hY (fun x => (V x).curve) (fun x => (V x).toCurve) hvCurve hjoint
  have hcov : (etaleTopology Y.toSchPseudofunctor).CoversTop
      (fun x : ULift.{u + 1} A =>
        ⟨AlgSpace.ofScheme.obj (V x.down).curve, (V x.down).toCurve, hvCurve x.down⟩) := by
    intro Q
    refine (etaleTopology Y.toSchPseudofunctor).superset_covering ?_ (hcov_u Q)
    intro Z' g hg
    obtain ⟨x, ⟨hZ⟩⟩ := hg
    exact ⟨ULift.up x, ⟨hZ⟩⟩
  exact ⟨A, aT, haEt, haSurj, V, r, hAff, hrEt, hry, hcell, hvBase, hvCurve, hcov⟩

end HodgeAtoms
