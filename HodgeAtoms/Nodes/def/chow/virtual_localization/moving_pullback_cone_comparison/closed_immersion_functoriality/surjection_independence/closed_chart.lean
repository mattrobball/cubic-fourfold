module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_product
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartSection
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.line_combination
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.AffineSpace
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.line_combination.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.coordinates
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.matrix_family
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.line_terminal
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism.api
import Mathlib.AlgebraicGeometry.AffineSpace
import HodgeAtoms.Nodes.«def».section_elements_precomp.api

/-!
# The line family of two sections is a closed immersion near an end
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

/-- The product of a scheme with the line, by its maps. -/
private theorem exists_line_product (T : Scheme.{0}) :
    ∃ (Tt : Scheme.{0}) (f : Tt ⟶ T) (t : Γ(Tt, ⊤)), ∀ {R : Scheme.{0}} (g : R ⟶ T) (t' : Γ(R, ⊤)),
      ∃! k : R ⟶ Tt, k ≫ f = g ∧ k.appTop t = t' := by
  refine ⟨𝔸(Unit; T), 𝔸(Unit; T) ↘ T, AffineSpace.coord T (), fun {R} g t' => ?_⟩
  refine ⟨AffineSpace.homOfVector g fun _ => t', ⟨AffineSpace.homOfVector_over _ _,
    AffineSpace.homOfVector_appTop_coord _ _ _⟩, ?_⟩
  rintro k ⟨h1, h2⟩
  refine AffineSpace.hom_ext ?_ ?_
  · rw [h1, AffineSpace.homOfVector_over]
  · intro i
    rw [AffineSpace.homOfVector_appTop_coord]
    exact h2

/-- The components of a cell over `X`. -/
private theorem exists_cell_components {D T' T C X : StackInGroupoids.{0}}
    (a : StackInGroupoids.Hom D T') (b : StackInGroupoids.Hom T' T) (p : StackInGroupoids.Hom T X)
    (q : StackInGroupoids.Hom D C) (ζ : StackInGroupoids.Hom C X)
    (χ : @Iso (D.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((a.vcomp b).vcomp p) (q.vcomp ζ)) :
    ∃ L : ∀ d : D.toSchPseudofunctor.CoGrothendieck,
        (map (b.vcomp p)).obj ((map a).obj d) ⟶ (map ζ).obj ((map q).obj d),
      (∀ d, IsIso (L d)) ∧ (∀ d, (L d).base = 𝟙 d.base) ∧
      (∀ {d' d : D.toSchPseudofunctor.CoGrothendieck} (f : d' ⟶ d),
        (map (b.vcomp p)).map ((map a).map f) ≫ L d = L d' ≫ (map ζ).map ((map q).map f)) ∧
      ∀ d, L d = (coGrothendieckMapIso χ).hom.app d := by
  refine ⟨fun d => (coGrothendieckMapIso χ).hom.app d, fun d => ?_, fun d => ?_, fun {d' d} f => ?_,
    fun d => rfl⟩
  · exact inferInstanceAs (IsIso ((coGrothendieckMapIso χ).hom.app d))
  · exact congrArg (fun f => f.base) (coGrothendieckMapIso_hom_app χ d)
  · have h := (coGrothendieckMapIso χ).hom.naturality f
    simp only [map_vcomp_map] at h ⊢
    exact h

/-- Arrows of test points of the total space of a bundle are arrows of test points of the base
compatible with the universal section. -/
private theorem existsUnique_total_arrow {X : StackInGroupoids.{0}} {hX : IsDeligneMumford X}
    {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E)
    {x z : V.total.toSchPseudofunctor.CoGrothendieck} (δ : (map V.proj).obj x ⟶ (map V.proj).obj z)
    (hδ : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map δ.op
        (V.universal.1 (op z)) = V.universal.1 (op x)) :
    ∃! c : x ⟶ z, (map V.proj).map c = δ := by
  have hrep := Eq.mp (congrArg CategoryTheory.Functor.IsEquivalence
    (sectionElementsPrecomp_def _ _ V.universal)) V.represents
  obtain ⟨c, hc⟩ := hrep.full.map_surjective (X := op z) (Y := op x)
    (Functor.Elements.homMk δ.op hδ)
  have hc' : (map V.proj).map c.unop = δ := congrArg (fun f => f.hom.unop) hc
  refine ⟨c.unop, hc', fun c' H => Quiver.Hom.op_inj (hrep.faithful.map_injective
    (a₁ := c'.op) (a₂ := c) (Functor.Elements.hom_ext (congrArg Quiver.Hom.op (H.trans hc'.symm))))⟩

/-- **Closed charts near an end of the line family.** Let `H : C × A¹ ⟶ V × A¹` be the line family of the
sections `σ₀`, `σ₁`, with parameter function `τ`. On a chart `u` of `W` which trivializes the bundle, let `σ₀`
be given by a closed immersion `φ₀` of the chart `y` of `C` in the total space and let the coordinates of
`σ₁` be a matrix times those of `σ₀`. Then each point of a test point `z` of `V × A¹` over `u` at which `τ`
vanishes has an open neighbourhood over which `H` is a closed immersion. -/
theorem exists_closed_chart_of_line {W C : StackOver S} (hW : IsDeligneMumford W.X) {r : ℕ}
    {N : StackFiniteLocallyFreeModule W.X} (V : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW r N)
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
    -- the chart
    {u : W.X.toSchPseudofunctor.CoGrothendieck} {y : C.X.toSchPseudofunctor.CoGrothendieck}
    (m : (map ζ.left).obj y ⟶ u) (hm : Nonempty (IsTerminal (CostructuredArrow.mk m)))
    {I : Type} [Fintype I] (e : N.pullback u ≅ FiniteLocallyFreeSheaf.free u.base I)
    (φ₀ φ₁ : Over.mk m.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
      ((totalSpaceScheme u.base).obj (N.pullback u)))
    (closed : AlgebraicGeometry.IsClosedImmersion φ₀.left)
    (h₀ : σ₀.1 (op y) = bundleChartSection N m φ₀) (h₁ : σ₁.1 (op y) = bundleChartSection N m φ₁)
    (A : Matrix I I Γ(u.base, ⊤))
    (hA : totalSpaceFreeHomEquiv I (Over.mk m.base)
        (φ₁ ≫ (MorphismProperty.Over.forget _ _ u.base).map ((totalSpaceScheme u.base).map e.hom)) =
      (A.map (Scheme.Hom.appTop m.base)).mulVec (totalSpaceFreeHomEquiv I (Over.mk m.base)
        (φ₀ ≫ (MorphismProperty.Over.forget _ _ u.base).map ((totalSpaceScheme u.base).map e.hom))))
    -- the point
    (z : (arrowHomotopyProdA1 (K := K) (bundleTotalSpace hW V)).X.toSchPseudofunctor.CoGrothendieck)
    (k : (map V.proj).obj ((map (arrowHomotopyProdFst (K := K) (bundleTotalSpace hW V)).left).obj z) ⟶ u)
    (a : z.base) (ha : a ∉ z.base.basicOpen (τ z)) :
    ∃ (z' : (arrowHomotopyProdA1 (K := K) (bundleTotalSpace hW V)).X.toSchPseudofunctor.CoGrothendieck)
      (f : z' ⟶ z) (a' : z'.base)
      (d : (arrowHomotopyProdA1 (K := K) C).X.toSchPseudofunctor.CoGrothendieck)
      (c : (map H.left).obj d ⟶ z'),
      IsOpenImmersion f.base ∧ f.base a' = a ∧
      Nonempty (IsTerminal (CostructuredArrow.mk c)) ∧
      AlgebraicGeometry.IsClosedImmersion (show d.base ⟶ z'.base from c.base) := by
  classical
  obtain ⟨coord, coord_comp, coord_univ, coord_eq⟩ := exists_totalSpace_coordinates (N.pullback u) e
  obtain ⟨κ, κ_smul, κ_map, κ_chart⟩ := exists_section_coordinates N u e
  let F := N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  let pV := (arrowHomotopyProdFst (K := K) (bundleTotalSpace hW V)).left
  let pC := (arrowHomotopyProdFst (K := K) C).left
  let π : StackInGroupoids.Hom (arrowHomotopyProdA1 (K := K) (bundleTotalSpace hW V)).X W.X :=
    pV.vcomp V.proj
  let πV := ((MorphismProperty.Over.forget _ _ u.base).obj
    ((totalSpaceScheme u.base).obj (N.pullback u))).hom
  have app_comp : ∀ {R R' R'' : Scheme.{0}} (f : R'' ⟶ R') (g : R' ⟶ R) (t : Γ(R, ⊤)),
      (f ≫ g).appTop t = f.appTop (g.appTop t) := by
    intro R R' R'' f g t
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  -- the coordinates of the two sections
  let v₀ : I → Γ(y.base, ⊤) := κ m (σ₀.1 (op y))
  let v₁ : I → Γ(y.base, ⊤) := κ m (σ₁.1 (op y))
  have hv₀ : v₀ = coord φ₀.left := by
    refine (congrArg (κ m) h₀).trans ((κ_chart m φ₀).trans (coord_eq _ φ₀).symm)
  have hv₁ : v₁ = (A.map (Scheme.Hom.appTop m.base)).mulVec (coord φ₀.left) := by
    refine (congrArg (κ m) h₁).trans ((κ_chart m φ₁).trans (hA.trans ?_))
    exact congrArg _ (coord_eq _ φ₀).symm
  -- the products with the line and the family of maps of schemes
  obtain ⟨Ct, fC, tC, univC⟩ := exists_line_product y.base
  obtain ⟨Vt, fV, tV, univV⟩ := exists_line_product ((MorphismProperty.Over.forget _ _ u.base).obj
    ((totalSpaceScheme u.base).obj (N.pullback u))).left
  obtain ⟨v, ⟨hvb, hvc⟩, -⟩ := coord_univ (fC ≫ m.base) ((1 - tC) • coord (fC ≫ φ₀.left) +
      tC • (A.map (fC ≫ m.base).appTop).mulVec (coord (fC ≫ φ₀.left)))
  obtain ⟨h, ⟨hhf, hht⟩, -⟩ := univV v tC
  have hmul : fC.appTop ∘ v₁ = (A.map (fC ≫ m.base).appTop).mulVec (coord (fC ≫ φ₀.left)) := by
    rw [hv₁, coord_comp]
    funext i
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply,
      app_comp]
    rfl
  have hc : coord (h ≫ fV) = (1 - tC) • (fC.appTop ∘ v₀) + tC • (fC.appTop ∘ v₁) := by
    rw [hhf, hvc, hmul, hv₀, coord_comp]
  -- the map of schemes given by the point
  let χk := bundleChartMorphism V k
  obtain ⟨ρ₀, ⟨hρf, hρt⟩, -⟩ := univV χk.left (τ z)
  have hx : ρ₀ a ∉ Vt.basicOpen tV := by
    intro H'
    refine ha ?_
    have h1 : ρ₀ ⁻¹ᵁ Vt.basicOpen tV = z.base.basicOpen (τ z) :=
      (Scheme.Hom.preimage_basicOpen_top ρ₀ tV).trans (congrArg _ hρt)
    rw [← h1]
    exact H'
  obtain ⟨O, haO, hO⟩ := exists_isClosedImmersion_line_family πV m.base coord coord_comp coord_univ
    φ₀.left (Over.w φ₀) closed A fC tC fV tV univC univV h hht (by
      rw [← Category.assoc, hhf]; exact hvb) (by rw [hhf]; exact hvc) (ρ₀ a) hx
  -- the open part of the chart
  let ι : (ρ₀ ⁻¹ᵁ O).toScheme ⟶ z.base := (ρ₀ ⁻¹ᵁ O).ι
  let z' : (arrowHomotopyProdA1 (K := K) (bundleTotalSpace hW V)).X.toSchPseudofunctor.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.domainCartesianLift z.fiber ι
  let f : z' ⟶ z := Pseudofunctor.CoGrothendieck.cartesianLift z.fiber ι
  have hpb : IsPullback (pullback.fst (h ∣_ O) (ρ₀ ∣_ O) ≫ (h ⁻¹ᵁ O).ι) (pullback.snd (h ∣_ O) (ρ₀ ∣_ O))
      h (ι ≫ ρ₀) := by
    have h1 := (IsPullback.of_hasPullback (h ∣_ O) (ρ₀ ∣_ O)).paste_horiz (isPullback_morphismRestrict h O).flip
    rw [morphismRestrict_ι] at h1
    exact h1
  -- the values on test points
  let val : ∀ (w : (arrowHomotopyProdA1 (K := K)
      (bundleTotalSpace hW V)).X.toSchPseudofunctor.CoGrothendieck) (_ : (map π).obj w ⟶ u),
      I → Γ(w.base, ⊤) := fun w b => κ b (V.universal.1 (op ((map pV).obj w)))
  have hπ : ∀ {w' w : (arrowHomotopyProdA1 (K := K)
      (bundleTotalSpace hW V)).X.toSchPseudofunctor.CoGrothendieck} (g : w' ⟶ w),
      (map π).map g = (map V.proj).map ((map pV).map g) := fun g => map_vcomp_map _ _ g
  have val_map : ∀ {w' w : (arrowHomotopyProdA1 (K := K)
      (bundleTotalSpace hW V)).X.toSchPseudofunctor.CoGrothendieck} (g : w' ⟶ w)
      (b : (map π).obj w ⟶ u),
      val w' ((map π).map g ≫ b) = (Scheme.Hom.appTop g.base) ∘ val w b := by
    intro w' w g b
    have h1 := V.universal.2 ((map pV).map g).op
    refine Eq.trans ?_ (κ_map ((map V.proj).map ((map pV).map g)) b (V.universal.1 (op ((map pV).obj w))))
    dsimp only [val]
    rw [hπ]
    exact (congrArg (κ ((map V.proj).map ((map pV).map g) ≫ b)) h1).symm
  obtain ⟨L, L_iso, L_base, L_nat, L_eq⟩ := exists_cell_components H.left pV V.proj pC ζ.left χ
  obtain ⟨d, c, hcb, hterm⟩ := exists_terminal_arrow_of_line_family H.left pC π ζ.left L L_iso L_base
    L_nat (fun d => τ d) τ_map τ_arrow τ_obj m hm (fun w => τ w) τ_map val val_map z'
    ((map π).map f ≫ k) (fun {w} δ hδ hδτ => by
      have h1 : (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map δ.op
          (V.universal.1 (op ((map pV).obj z'))) = V.universal.1 (op ((map pV).obj w)) := by
        refine (κ (δ ≫ (map π).map f ≫ k)).injective ?_
        exact (κ_map δ _ _).trans hδ.symm
      obtain ⟨c₁, hc₁, hu₁⟩ := existsUnique_total_arrow V (x := (map pV).obj w) (z := (map pV).obj z') δ h1
      have hb₁ : (show w.base ⟶ z'.base from c₁.base) = δ.base := congrArg (fun g => g.base) hc₁
      obtain ⟨c₂, hc₂, hu₂⟩ := τ_arrow (z' := w) (z := z') c₁ (by rw [hb₁]; exact hδτ)
      refine ⟨c₂, (hπ c₂).trans ((congrArg (map V.proj).map hc₂).trans hc₁),
        fun c₃ h₃ => hu₂ _ (hu₁ _ ((hπ c₃).symm.trans h₃))⟩)
    Hτ v₀ v₁ (fun d ε => by
      have hs : ∀ σ : ((map ζ.left).op ⋙ N.carrier.val.presheaf ⋙
          CategoryTheory.forget AddCommGrpCat).sections,
          κ ((map ζ.left).map ε ≫ m) (σ.1 (op ((map pC).obj d))) =
            (Scheme.Hom.appTop (show d.base ⟶ y.base from ε.base)) ∘ κ m (σ.1 (op y)) := by
        intro σ
        refine (congrArg (κ ((map ζ.left).map ε ≫ m)) (σ.2 ε.op)).symm.trans ?_
        exact κ_map ((map ζ.left).map ε) m (σ.1 (op y))
      have h1 : V.universal.1 (op ((map pV).obj ((map H.left).obj d))) = F.map (L d).op
          (lineCombination N ((map ζ.left).obj ((map pC).obj d)) (τ d) (σ₀.1 (op ((map pC).obj d)))
            (σ₁.1 (op ((map pC).obj d)))) := by
        rw [L_eq]; exact hH d
      refine (congrArg (κ (L d ≫ (map ζ.left).map ε ≫ m)) h1).trans ((κ_map (L d) _ _).trans ?_)
      have h2 : ∀ (g : d.base ⟶ d.base) (x : I → Γ(d.base, ⊤)), g = 𝟙 _ → g.appTop ∘ x = x := by
        rintro g x rfl
        funext i
        simp
      refine (h2 _ _ (L_base d)).trans ?_
      rw [lineCombination_eq]
      refine (map_add (κ ((map ζ.left).map ε ≫ m)) _ _).trans ?_
      refine (congrArg₂ (· + ·) (κ_smul _ _ _) (κ_smul _ _ _)).trans ?_
      rw [hs σ₀, hs σ₁])
    fC tC univC (fV ≫ πV) (fun g => coord (g ≫ fV)) tV (fun g g' => by
      rw [Category.assoc, coord_comp]) (fun g g' h1 h2 h3 => by
      refine (univV (g' ≫ fV) (g'.appTop tV)).unique ⟨?_, h3⟩ ⟨rfl, rfl⟩
      refine (coord_univ ((g' ≫ fV) ≫ πV) (coord (g' ≫ fV))).unique ⟨?_, h2⟩ ⟨rfl, rfl⟩
      rw [Category.assoc, h1, Category.assoc]) h hht (by
      rw [← Category.assoc, hhf]; exact hvb) hc (ι ≫ ρ₀) (by
      exact (app_comp ι ρ₀ tV).trans ((congrArg ι.appTop hρt).trans (τ_map f).symm)) (by
      rw [Category.assoc, ← Category.assoc ρ₀, hρf]
      exact congrArg (ι ≫ ·) (Over.w χk)) (by
      refine Eq.trans ?_ (val_map f k).symm
      dsimp only
      rw [Category.assoc, hρf, coord_comp]
      refine congrArg (ι.appTop ∘ ·) ?_
      refine (coord_eq _ χk).trans ((κ_chart k χk).symm.trans ?_)
      exact congrArg (κ k) ((bundleChartMorphism_eq_iff V k χk).1 rfl).symm) hpb
  refine ⟨z', f, ⟨a, haO⟩, ⟨_, d⟩, c, ?_, rfl, hterm, ?_⟩
  · exact inferInstanceAs (IsOpenImmersion (ρ₀ ⁻¹ᵁ O).ι)
  · have h1 : AlgebraicGeometry.IsClosedImmersion (pullback.snd (h ∣_ O) (ρ₀ ∣_ O)) := inferInstance
    exact hcb ▸ h1

end HodgeAtoms.Stack
