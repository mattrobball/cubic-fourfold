module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_product
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartSection
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.line_combination
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.AffineSpace
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.closed_chart
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.terminal_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.support_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp

/-!
# The line family of two sections is a closed immersion near the points of an end
-/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)

/-- An arrow between test points of the stack of a scheme over a given map, after applying a map to `X`. -/
private theorem exists_chart_arrow {X : StackInGroupoids.{0}} {T T' : Scheme.{0}}
    (t : StackInGroupoids.Hom (schemeStack T) X) (f : T' ⟶ T) :
    ∃ k : schemePointObject ((schemeStackMap f).vcomp t) ⟶ schemePointObject t, k.base = f := by
  obtain ⟨k, hk⟩ := exists_schemeStack_arrow (𝟙 T' ≫ f) (𝟙 T) f
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  exact ⟨(map t).map k, hk⟩

/-- **Closed charts at the points of an end of the line family.** Let `H : C × A¹ ⟶ V × A¹` be the line
family of the sections `σ₀`, `σ₁` with parameter `τ`, and suppose that near each point of `W` there is an étale
chart trivializing the bundle over which `σ₀` gives a closed immersion and the coordinates of `σ₁` are a
matrix times those of `σ₀`. If `g : G ⟶ V × A¹` is a map along which `τ` vanishes, each point of `G` maps to a
point of an étale chart of `V × A¹` over which `H` is a closed immersion. -/
theorem exists_closed_schemeChart_of_line {W C : StackOver S} (hW : IsDeligneMumford W.X) {r : ℕ}
    {N : StackFiniteLocallyFreeModule W.X} (V : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW r N)
    (hP : IsDeligneMumford (arrowHomotopyProdA1 (K := K) (bundleTotalSpace hW V)).X)
    (ζ : StackOver.Hom C W)
    (σ₀ σ₁ : ((map ζ.left).op ⋙ N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).sections)
    -- the parameter on test points of the products with the line
    (τ : ∀ {Y : StackOver S} (z : (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor.CoGrothendieck),
      Γ(z.base, ⊤))
    (τ_map : ∀ {Y : StackOver S}
      {z' z : (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor.CoGrothendieck} (f : z' ⟶ z),
      τ z' = (Scheme.Hom.appTop f.base) (τ z))
    (τ_arrow : ∀ {Y : StackOver S}
      {z' z : (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor.CoGrothendieck}
      (β : (map (arrowHomotopyProdFst (K := K) Y).left).obj z' ⟶
        (map (arrowHomotopyProdFst (K := K) Y).left).obj z),
      τ z' = (Scheme.Hom.appTop (show z'.base ⟶ z.base from β.base)) (τ z) →
      ∃! f : z' ⟶ z, (map (arrowHomotopyProdFst (K := K) Y).left).map f = β)
    (τ_obj : ∀ {Y : StackOver S} (y : Y.X.toSchPseudofunctor.CoGrothendieck)
      (t : Γ(y.base, ⊤)), ∃ (x : (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor.obj
          ⟨op y.base⟩)
        (i : (map (arrowHomotopyProdFst (K := K) Y).left).obj ⟨y.base, x⟩ ⟶ y),
      i.base = 𝟙 y.base ∧ τ (⟨y.base, x⟩ :
        (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor.CoGrothendieck) = t)
    -- the line family
    (H : StackOver.Hom (arrowHomotopyProdA1 (K := K) C)
      (arrowHomotopyProdA1 (K := K) (bundleTotalSpace hW V)))
    (Hτ : ∀ z : (arrowHomotopyProdA1 (K := K) C).X.toSchPseudofunctor.CoGrothendieck,
      τ ((map H.left).obj z) = τ z)
    (χ : @Iso ((arrowHomotopyProdA1 (K := K) C).X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((H.left.vcomp (arrowHomotopyProdFst (K := K) (bundleTotalSpace hW V)).left).vcomp V.proj)
      ((arrowHomotopyProdFst (K := K) C).left.vcomp ζ.left))
    (hH : ∀ z : (arrowHomotopyProdA1 (K := K) C).X.toSchPseudofunctor.CoGrothendieck,
      V.universal.1 (op ((map (arrowHomotopyProdFst (K := K) (bundleTotalSpace hW V)).left).obj
          ((map H.left).obj z))) =
        (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          ((coGrothendieckMapIso χ).hom.app z).op
          (lineCombination N ((map ζ.left).obj
              ((map (arrowHomotopyProdFst (K := K) C).left).obj z)) (τ z)
            (σ₀.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj z)))
            (σ₁.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj z)))))
    -- the charts
    (charts : ∀ x : StackPoints W.X, ∃ (U : Scheme.{0}) (j : StackInGroupoids.Hom (schemeStack U) W.X)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) j) (u₀ : U), StackPoints.ofScheme j u₀ = x ∧
      ∃ (y : C.X.toSchPseudofunctor.CoGrothendieck)
        (m : (map ζ.left).obj y ⟶ schemePointObject j)
        (_ : Nonempty (IsTerminal (CostructuredArrow.mk m))) (I : Type) (_ : Fintype I)
        (e : N.pullback (schemePointObject j) ≅ FiniteLocallyFreeSheaf.free (schemePointObject j).base I)
        (φ₀ φ₁ : Over.mk m.base ⟶ (MorphismProperty.Over.forget _ _ (schemePointObject j).base).obj
          ((totalSpaceScheme (schemePointObject j).base).obj (N.pullback (schemePointObject j))))
        (A₀ : Matrix I I Γ((schemePointObject j).base, ⊤)),
        AlgebraicGeometry.IsClosedImmersion φ₀.left ∧
        σ₀.1 (op y) = bundleChartSection N m φ₀ ∧ σ₁.1 (op y) = bundleChartSection N m φ₁ ∧
        totalSpaceFreeHomEquiv I (Over.mk m.base) (φ₁ ≫ (MorphismProperty.Over.forget _ _ _).map
            ((totalSpaceScheme _).map e.hom)) =
          (A₀.map (Scheme.Hom.appTop m.base)).mulVec (totalSpaceFreeHomEquiv I (Over.mk m.base)
            (φ₀ ≫ (MorphismProperty.Over.forget _ _ _).map ((totalSpaceScheme _).map e.hom))))
    -- a map along which the parameter vanishes
    {G : StackOver S} (hG : IsDeligneMumford G.X)
    (g : StackOver.Hom G (arrowHomotopyProdA1 (K := K) (bundleTotalSpace hW V)))
    (hg : ∀ q : G.X.toSchPseudofunctor.CoGrothendieck, τ ((map g.left).obj q) = 0)
    (x : StackPoints G.X) :
    ∃ (A P : Scheme.{0}) (v : StackInGroupoids.Hom (schemeStack A)
        (arrowHomotopyProdA1 (K := K) (bundleTotalSpace hW V)).X)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) v) (a : A)
      (d : StackInGroupoids.Hom (schemeStack P) (arrowHomotopyProdA1 (K := K) C).X) (q : P ⟶ A),
      StackPoints.ofScheme v a = stackPointsMap g.left x ∧
      AlgebraicGeometry.IsClosedImmersion q ∧
      IsTwoCartesian d (schemeStackMap q) H.left v := by
  -- an étale chart of `V × A¹` at the point, refined to lie over a good chart of `W`
  obtain ⟨A, -, v, hv, a, hva⟩ := exists_affine_etale_chart_point hP (stackPointsMap g.left x)
  let w : StackInGroupoids.Hom (schemeStack A) W.X :=
    v.vcomp ((arrowHomotopyProdFst (K := K) (bundleTotalSpace hW V)).left.vcomp V.proj)
  obtain ⟨U, j, hj, u₀, hu₀, y, m, hm, I, hI, e, φ₀, φ₁, A₀, closed₀, s₀, s₁, hA₀⟩ :=
    charts (StackPoints.ofScheme w a)
  obtain ⟨O, -, p, vO, o, hp, hpo, ⟨i⟩⟩ := exists_affine_etale_chart_lift j hj w u₀ a hu₀
  let v' := (schemeStackMap p).vcomp v
  have hv' : IsRepresentableWith (HoldsViaSome @Etale) v' :=
    isRepresentableWith_etale_ofPresheafHom_vcomp p v hv
  let z := schemePointObject v'
  have hz : StackPoints.ofScheme v' o = stackPointsMap g.left x := by
    rw [← hva, ← hpo]
    exact ofScheme_schemeStackMap_vcomp v p o
  obtain ⟨k₀, -⟩ := exists_chart_arrow j vO
  let k : (map V.proj).obj ((map (arrowHomotopyProdFst (K := K) (bundleTotalSpace hW V)).left).obj z) ⟶
      schemePointObject j :=
    (coGrothendieckMapIso i).inv.app (⟨O, show ULift.{1} (Discrete (O ⟶ O)) from ⟨⟨𝟙 O⟩⟩⟩ :
      (schemeStack O).toSchPseudofunctor.CoGrothendieck) ≫ k₀
  -- the parameter vanishes at the point
  have hτo : o ∉ z.base.basicOpen (τ z) := by
    intro hmem
    obtain ⟨B, -, vG, -, b, hb⟩ := exists_affine_etale_chart_point hG x
    have hb' : StackPoints.ofScheme v' o = StackPoints.ofScheme (vG.vcomp g.left) b := by
      rw [hz, ← hb, stackPointsMap_ofScheme_comp]
    obtain ⟨L, hL, -, w', s, hw', -, ⟨E⟩⟩ := exists_common_geometricPoint v' (vG.vcomp g.left) o b hb'
    let qL : G.X.toSchPseudofunctor.CoGrothendieck := (map vG).obj
      ⟨Spec (CommRingCat.of L), show ULift.{1} (Discrete (Spec (CommRingCat.of L) ⟶ B)) from ⟨⟨s⟩⟩⟩
    obtain ⟨kL, hkL⟩ := exists_schemeStack_arrow w' (𝟙 O) w' (Category.comp_id _)
    let κ : (map g.left).obj qL ⟶ z :=
      (Pseudofunctor.CoGrothendieck.ι _ (Spec (CommRingCat.of L))).map E.inv ≫ (map v').map kL
    have hκ : κ.base = w' := (congrArg (𝟙 _ ≫ ·) hkL).trans (Category.id_comp _)
    have hz0 : (Scheme.Hom.appTop w') (τ z) = 0 := by
      rw [← hκ]
      exact (τ_map κ).symm.trans (hg qL)
    have hpt : (w' ⁻¹ᵁ z.base.basicOpen (τ z)) = ⊥ := by
      refine (Scheme.Hom.preimage_basicOpen_top w' (τ z)).trans ?_
      rw [hz0]
      exact Scheme.basicOpen_zero _ _
    let pt : Spec (CommRingCat.of L) := (⊥ : PrimeSpectrum L)
    have hmem' : pt ∈ (w' ⁻¹ᵁ z.base.basicOpen (τ z)) := by
      change w' pt ∈ z.base.basicOpen (τ z)
      rw [hw' pt]
      exact hmem
    rw [hpt] at hmem'
    exact hmem'
  obtain ⟨z', f, a', d, c, hf, hfa, hc, hcl⟩ := exists_closed_chart_of_line hW V ζ σ₀ σ₁ τ τ_map τ_arrow
    τ_obj H Hτ χ hH m hm e φ₀ φ₁ closed₀ s₀ s₁ A₀ hA₀ z k o hτo
  -- the chart of `V × A¹` with object `z'`
  let fb : z'.base ⟶ O := f.base
  have hfb : IsOpenImmersion fb := hf
  let v'' := (schemeStackMap fb).vcomp v'
  have hv'' : IsRepresentableWith (HoldsViaSome @Etale) v'' :=
    isRepresentableWith_etale_ofPresheafHom_vcomp fb v' hv'
  obtain ⟨k'', hk''⟩ := exists_chart_arrow v' fb
  have grp := (arrowHomotopyProdA1 (K := K) (bundleTotalSpace hW V)).X.isGroupoid
  obtain ⟨θ, hθb, hθ⟩ := StackBigFlatSite.factor_over _ grp f k'' (𝟙 z'.base)
    ((Category.id_comp _).trans hk'')
  obtain ⟨θ', hθ'b, hθ'⟩ := StackBigFlatSite.factor_over _ grp k'' f (𝟙 z'.base)
    ((Category.id_comp _).trans hk''.symm)
  have hθθ' : θ' ≫ θ = 𝟙 _ := by
    refine eq_of_comp_eq_of_base_eq _ grp _ _ k'' ?_ ?_
    · exact (congrArg₂ (· ≫ ·) hθ'b hθb).trans (Category.comp_id _)
    · rw [Category.assoc, hθ, hθ', Category.id_comp]
  have hc' : Nonempty (IsTerminal (CostructuredArrow.mk (c ≫ θ))) := by
    refine (terminal_arrow_iff (c ≫ θ)).2 fun d' γ => ?_
    have hθ'θ : θ ≫ θ' = 𝟙 _ := by
      refine eq_of_comp_eq_of_base_eq _ grp _ _ f ?_ ?_
      · exact (congrArg₂ (· ≫ ·) hθb hθ'b).trans (Category.comp_id _)
      · rw [Category.assoc, hθ', hθ, Category.id_comp]
    obtain ⟨δ, hδ, hu⟩ := (terminal_arrow_iff c).1 hc d' (γ ≫ θ')
    refine ⟨δ, ?_, fun δ' hδ' => hu δ' ?_⟩
    · change (map H.left).map δ ≫ c ≫ θ = γ
      rw [← Category.assoc, hδ, Category.assoc, hθθ', Category.comp_id]
    · rw [← hδ']
      change (map H.left).map δ' ≫ c = ((map H.left).map δ' ≫ c ≫ θ) ≫ θ'
      rw [Category.assoc, Category.assoc, hθ'θ, Category.comp_id]
  obtain ⟨jd, hjd⟩ := exists_isTwoCartesian_of_isTerminal v'' d (c ≫ θ) hc'
  refine ⟨z'.base, d.base, v'', hv'', a', jd, _, ?_, ?_, hjd⟩
  · rw [← hz]
    exact (ofScheme_schemeStackMap_vcomp v' fb a').trans (congrArg _ hfa)
  · have h1 : (show d.base ⟶ z'.base from (c ≫ θ).base) = c.base := by
      exact (congrArg (c.base ≫ ·) hθb).trans (Category.comp_id _)
    rw [h1]
    exact hcl

end HodgeAtoms.Stack
