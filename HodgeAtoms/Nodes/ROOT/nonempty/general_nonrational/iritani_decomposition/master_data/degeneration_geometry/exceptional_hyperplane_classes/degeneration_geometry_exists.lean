module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.transverse_exceptional_intersection.smooth_pair_etale_coordinates.smooth_closed_pair_regular_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.closed_immersion_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.lifted_action
public import HodgeAtoms.Nodes.«def».projective_variety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.scaling_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.exceptional_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.deformation_center_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.ordinary_exceptional_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.deformation_exceptional_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.tautological_o1_iso_of_chart_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.Order.SuccPred.Fin
public import TauCeti.CategoryTheory.EquivalenceRelation

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

set_option quotPrecheck false

local notation "PL" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Zov[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Cn[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "φ[" X "," I "]" => (Over.homMk (I).blowUpπ rfl : Bl[X,I] ⟶ X)
local notation "slice[" X "," e "]" =>
  CartesianMonoidalCategory.lift (𝟙 X) (toUnit X ≫ e)
local notation "π[" I "]" =>
  ((I).comapIso (I).blowUpπ).hom ≫ pullback.snd (I).blowUpπ (I).subschemeι

/-- The degeneration geometry exists for a smooth connected projective complex variety
and a smooth connected closed subvariety of codimension at least two, for the standard
scalar torus action on the projective line. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists"]
theorem degenerationGeometryExists
    (X : Over S)
    (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (Z : X.left.IdealSheafData)
    [ConnectedSpace Z.subscheme] [AlgebraicGeometry.IsIntegral Z.subscheme]
    [Smooth (Z.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : Z.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (Z.subschemeι z)) :
    Nonempty (degenerationGeometry X Z
      ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1), projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) := by
  -- child: scaling identification
  have hscale := degenerationScalingIdentification
  -- child: invariance of the deformation exceptional divisor under any lifted action
  have hinv := degenerationExceptionalInvariance (X ⊗ PL) Cn[X,Z]
    (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
    (projectiveLineScalingProductAction X (projectiveLineChartAction (k := ℂ) (index := Fin 1)))
    (deformationCenterInvariance (k := ℂ) (index := Fin 1) X Z)
  -- child: ordinary exceptional divisor data
  have hcenterRegular : IsRegularClosedImmersion Z.subschemeι := by
    have : IsProjective X.hom := hX.2
    refine ⟨inferInstance, fun z => ?_⟩
    obtain ⟨U, hU, hz, s, hrs, hspan⟩ :=
      smooth_closed_pair_regular_immersion X.left Z.subscheme Z.subschemeι r X.hom
        (Z.subschemeι ≫ X.hom) rfl hcodim z
    refine ⟨⟨U, hU⟩, hz, List.ofFn s, hrs, ?_⟩
    refine Eq.trans ?_ hspan
    dsimp [Ideal.ofList]
    congr 1
    ext x
    simp [List.mem_ofFn]
  have hord := degenerationOrdinaryExceptionalData X Z hcenterRegular
  have hU : (𝟙_ Z.subscheme.Modules).IsQuasicoherent :=
    TauCeti.AlgebraicGeometry.isQuasicoherent_unit Z.subscheme
  have hP : IsIso (@Scheme.Modules.projectiveBundleπ _ (𝟙_ Z.subscheme.Modules) hU) := by
    obtain ⟨_, _, h⟩ := structure_sheaf_projective_bundle_is_iso Z.subscheme
    exact h
  -- child: deformation exceptional divisor data
  have hdef := degenerationDeformationExceptionalData X Z hcenterRegular hU hP
  -- child: the fixed components and the fixed locus
  have hfix := degenerationFixedComponents X hX Z r hr hcodim
  have hlifted :
      ∃ (lifted : ModObj T (Bl[X ⊗ PL, Cn[X,Z]])),
        letI : ModObj T (Bl[X ⊗ PL, Cn[X,Z]]) := lifted
        letI : ModObj T (X ⊗ PL) :=
          projectiveLineScalingProductAction X (projectiveLineChartAction (k := ℂ) (index := Fin 1))
        IsModHom T (φ[X ⊗ PL, Cn[X,Z]]) := by
    have hCker :
        (((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ
          scalingActionEndpoint (B := S) (0 : Fin 2)).left).ker = Cn[X,Z] := by
      let u : (Zov[X,Z] ⊗ 𝟙_ (Over S)).left ≅ (Cn[X,Z]).subscheme :=
        ((Over.forget S).mapIso (ρ_ Zov[X,Z])) ≪≫ masterBlowupCentreSubschemeIso X Z
      have hu : u.hom ≫ (Cn[X,Z]).subschemeι =
          ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ
            scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
        apply Limits.pullback.hom_ext
        · change ((ρ_ Zov[X,Z]).hom.left ≫ (masterBlowupCentreSubschemeIso X Z).hom) ≫
            (Cn[X,Z]).subschemeι ≫ (fst X PL).left = _
          rw [Category.assoc, masterBlowupCentreSubschemeIso_hom_comp_subschemeι_fst]
          simp [Over.tensorHom_left]
        · change ((ρ_ Zov[X,Z]).hom.left ≫ (masterBlowupCentreSubschemeIso X Z).hom) ≫
            (Cn[X,Z]).subschemeι ≫ (snd X PL).left = _
          rw [Category.assoc, masterBlowupCentreSubschemeIso_hom_comp_subschemeι_snd]
          have hcond := Limits.pullback.condition (f := Z.subschemeι ≫ X.hom) (g := 𝟙 S)
          rw [← Category.assoc, ← Category.assoc]
          change (Limits.pullback.fst (Z.subschemeι ≫ X.hom) (𝟙 S) ≫ Z.subschemeι ≫ X.hom) ≫ _ = _
          rw [hcond, Category.comp_id]
          simp [Over.tensorHom_left]
      rw [← hu, Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_subschemeι]
    rw [← hCker]
    exact (liftedActionOnZeroSectionBlowup X hX Z r hr hcodim).2
  obtain ⟨lifted, equivariant⟩ := hlifted
  obtain ⟨hInvariant, exAct, exEquiv⟩ := hinv lifted equivariant
  obtain ⟨hQC, eO, eO_over, hCO, qO, qO_epi, qO_charts⟩ := hord
  obtain ⟨c, c_over, hS, eD, eD_over, z0, z0_triv, z0_over, z0_ker, hCD, qD, qD_epi,
    qD_charts⟩ := hdef
  let cc : Zov[X,Z] ⟶ Bl[X ⊗ PL, Cn[X,Z]] :=
    Over.homMk (z0 ≫ (Cn[X,Z]).exceptionalDivisor.subschemeι) (by
      simp only [Over.mk_hom, Category.assoc]
      rw [reassoc_of% z0_over, Over.w])
  obtain ⟨st, sp, sp_eq, sp_exc, sp_over, inf, inf_over, hclosed, huniv⟩ :=
    hfix lifted equivariant cc z0_over z0_ker
  obtain ⟨isoO⟩ := tautologicalO1_iso_of_chart_quotient
    (⟨(Scheme.Hom.conormal Z.subschemeι).obj, hQC⟩ :
      TauCeti.AlgebraicGeometry.QuasicoherentSheaf Z.subscheme)
    (masterExceptionalProj X Z).left eO eO_over
    ((InvertibleSheaf.pullback Z.exceptionalDivisor.subschemeι).obj hCO.toInvertibleSheaf)
    qO qO_epi qO_charts
  obtain ⟨isoD⟩ := tautologicalO1_iso_of_chart_quotient
    (⟨_, hS⟩ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf Z.subscheme)
    (π[Cn[X,Z]] ≫ c.hom) eD eD_over
    ((InvertibleSheaf.pullback (Cn[X,Z]).exceptionalDivisor.subschemeι).obj hCD.toInvertibleSheaf)
    qD qD_epi qD_charts
  let eW : Bl[X ⊗ PL, Cn[X,Z]] ≅ masterBlowup X Z := (masterBlowupIso X Z).symm
  have heW_inv_left : eW.inv.left = eqToHom (masterBlowup_left X Z) :=
    masterBlowupIso_hom_left X Z
  have heW_hom_left : eW.hom.left = eqToHom (masterBlowup_left X Z).symm :=
    masterBlowupIso_inv_left X Z
  have hbd : eW.hom ≫ masterBlowupBlowdown X Z = φ[X ⊗ PL, Cn[X,Z]] := by
    rw [← masterBlowupIso_hom_comp_blowdown X Z]
    change (masterBlowupIso X Z).inv ≫ (masterBlowupIso X Z).hom ≫ _ = _
    rw [Iso.inv_hom_id_assoc]
  have hbd' : masterBlowupBlowdown X Z = eW.inv ≫ φ[X ⊗ PL, Cn[X,Z]] :=
    (masterBlowupIso_hom_comp_blowdown X Z).symm
  have hji : masterBlowupExceptionalι X Z =
      (Over.homMk (Cn[X,Z]).exceptionalDivisor.subschemeι rfl :
        Over.mk ((Cn[X,Z]).exceptionalDivisor.subschemeι ≫ (Cn[X,Z]).blowUpπ ≫ (X ⊗ PL).hom) ⟶
          Bl[X ⊗ PL, Cn[X,Z]]) ≫ eW.hom := by
    rw [← masterBlowupExceptionalι_comp_iso X Z]
    change _ = (masterBlowupExceptionalι X Z ≫ (masterBlowupIso X Z).hom) ≫ (masterBlowupIso X Z).inv
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let liftedW : ModObj T (masterBlowup X Z) :=
    letI := lifted
    letI : IsMonHom (Iso.refl T).hom := show IsMonHom (𝟙 T) from inferInstance
    ModObj.ofIso (Iso.refl T) eW
  have hcomp_left_eq : ∀ {A : Over S} (f : A ⟶ Bl[X ⊗ PL, Cn[X,Z]]),
      (f ≫ eW.hom).left ≫ eqToHom (masterBlowup_left X Z) = f.left := by
    intro A f
    change (f.left ≫ eW.hom.left) ≫ eqToHom (masterBlowup_left X Z) = f.left
    rw [heW_hom_left, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  refine ⟨{
    scaling_standard := ⟨Classical.choose hscale, Classical.choose_spec hscale⟩,
    centerRegular := hcenterRegular,
    action := liftedW,
    blowdown_equivariant := by
      let : ModObj T (Bl[X ⊗ PL, Cn[X,Z]]) := lifted
      let : ModObj T (masterBlowup X Z) := liftedW
      let : ModObj T (X ⊗ PL) :=
        projectiveLineScalingProductAction X (projectiveLineChartAction (k := ℂ) (index := Fin 1))
      constructor
      change ((𝟙 T ⊗ₘ eW.inv) ≫ lifted.smul ≫ eW.hom) ≫ masterBlowupBlowdown X Z =
        (T ◁ masterBlowupBlowdown X Z) ≫
          (projectiveLineScalingProductAction X
            (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul
      rw [Category.assoc, Category.assoc, hbd, hbd', MonoidalCategory.whiskerLeft_comp,
        Category.assoc]
      have h := equivariant.smul_hom
      change lifted.smul ≫ φ[X ⊗ PL, Cn[X,Z]] =
        (T ◁ φ[X ⊗ PL, Cn[X,Z]]) ≫
          (projectiveLineScalingProductAction X
            (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul at h
      rw [h]
      simp [MonoidalCategory.tensorHom_def],
    centerIso := c,
    centerIso_over := c_over,
    conormalQC := hQC,
    sumQC := hS,
    unitQC := hU,
    ordinaryExceptional := eO,
    ordinaryExceptional_over := eO_over,
    deformationExceptional := eD,
    deformationExceptional_over := eD_over,
    unitProjectiveBundle := hP,
    zeroSection := z0,
    zeroSection_trivial_summand := z0_triv,
    strictTransform := st,
    special := sp ≫ eW.hom,
    special_eq := by rw [hcomp_left_eq]; exact sp_eq,
    special_exceptional := by rw [hcomp_left_eq]; exact sp_exc,
    special_over := by rw [Category.assoc, hbd]; exact sp_over,
    infinityComponent := inf ≫ eW.hom,
    infinity_over := by rw [Category.assoc, hbd]; exact inf_over,
    centerComponent := cc ≫ eW.hom,
    center_eq := by rw [hcomp_left_eq]; rfl,
    center_over := by
      have h := congrArg CommaMorphism.left hbd
      change (cc.left ≫ eW.hom.left) ≫ (masterBlowupBlowdown X Z).left = _
      rw [Category.assoc, ← Over.comp_left, hbd]
      exact z0_over,
    center_intersection := by rw [hcomp_left_eq]; exact z0_ker,
    fixed_closed := by
      have hdesc : Limits.coprod.desc (Limits.coprod.desc (inf ≫ eW.hom) (sp ≫ eW.hom)) (cc ≫ eW.hom) =
          Limits.coprod.desc (Limits.coprod.desc inf sp) cc ≫ eW.hom := by
        apply Limits.coprod.hom_ext
        · apply Limits.coprod.hom_ext <;> simp
        · simp
      rw [hdesc, Over.comp_left]
      have : IsClosedImmersion (Limits.coprod.desc (Limits.coprod.desc inf sp) cc).left := hclosed
      have : IsIso eW.hom.left := ⟨eW.inv.left,
        congrArg CommaMorphism.left eW.hom_inv_id,
        congrArg CommaMorphism.left eW.inv_hom_id⟩
      exact IsClosedImmersion.comp _ _,
    fixed_universal := by
      intro Q f
      have hiff := huniv Q (f ≫ eW.inv)
      have hmem : (letI := liftedW; f ∈ (fixedPointFunctor T (masterBlowup X Z)).obj (Opposite.op Q)) ↔
          (letI := lifted; f ≫ eW.inv ∈ (fixedPointFunctor T (Bl[X ⊗ PL, Cn[X,Z]])).obj (Opposite.op Q)) := by
        change (T ◁ f) ≫ ((𝟙 T ⊗ₘ eW.inv) ≫ lifted.smul ≫ eW.hom) = snd T Q ≫ f ↔
          (T ◁ (f ≫ eW.inv)) ≫ lifted.smul = snd T Q ≫ (f ≫ eW.inv)
        rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc (T ◁ f),
          MonoidalCategory.tensorHom_def, MonoidalCategory.id_whiskerRight, Category.id_comp,
          Category.assoc, Category.assoc]
        constructor
        · intro h
          have h' := congrArg (· ≫ eW.inv) h
          simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h'
        · intro h
          have h' := congrArg (· ≫ eW.hom) h
          simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h'
      rw [hmem, hiff]
      have hdesc : Limits.coprod.desc (Limits.coprod.desc (inf ≫ eW.hom) (sp ≫ eW.hom)) (cc ≫ eW.hom) =
          Limits.coprod.desc (Limits.coprod.desc inf sp) cc ≫ eW.hom := by
        apply Limits.coprod.hom_ext
        · apply Limits.coprod.hom_ext <;> simp
        · simp
      simp only [hdesc, ← Category.assoc]
      constructor
      · rintro ⟨g, hg, hu⟩
        exact ⟨g, by simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using congrArg (· ≫ eW.hom) hg,
          fun g' hg' => hu g' (by simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using congrArg (· ≫ eW.inv) hg')⟩
      · rintro ⟨g, hg, hu⟩
        exact ⟨g, by simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using congrArg (· ≫ eW.inv) hg,
          fun g' hg' => hu g' (by simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using congrArg (· ≫ eW.hom) hg')⟩,
    ordinaryCartier := hCO,
    deformationCartier := hCD,
    ordinaryTautologicalIso := isoO,
    deformationTautologicalIso := isoD,
    deformationInvariant := by
      let E := (Cn[X,Z]).exceptionalDivisor
      change E.comap (((𝟙 T ⊗ₘ eW.inv) ≫ lifted.smul ≫ eW.hom).left ≫ eqToHom (masterBlowup_left X Z)) =
        E.comap ((snd T (masterBlowup X Z)).left ≫ eqToHom (masterBlowup_left X Z))
      have hL : ((𝟙 T ⊗ₘ eW.inv) ≫ lifted.smul ≫ eW.hom).left ≫ eqToHom (masterBlowup_left X Z) =
          (𝟙 T ⊗ₘ eW.inv).left ≫ lifted.smul.left := by
        rw [Over.comp_left, Category.assoc, hcomp_left_eq]
      have hR : (snd T (masterBlowup X Z)).left ≫ eqToHom (masterBlowup_left X Z) =
          (𝟙 T ⊗ₘ eW.inv).left ≫ (snd T (Bl[X ⊗ PL, Cn[X,Z]])).left := by
        rw [← heW_inv_left, ← Over.comp_left, ← Over.comp_left]
        congr 1
        simp [MonoidalCategory.tensorHom_def]
      rw [hL, hR, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, hInvariant],
    exceptionalAction := exAct,
    exceptional_equivariant := by
      let : ModObj T (Bl[X ⊗ PL, Cn[X,Z]]) := lifted
      let : ModObj T (masterBlowup X Z) := liftedW
      let : ModObj T (Over.mk ((Cn[X,Z]).exceptionalDivisor.subschemeι ≫
          (Cn[X,Z]).blowUpπ ≫ (X ⊗ PL).hom)) := exAct
      refine ⟨?_⟩
      have h := exEquiv.smul_hom
      change exAct.smul ≫ (Over.homMk (Cn[X,Z]).exceptionalDivisor.subschemeι rfl :
          Over.mk ((Cn[X,Z]).exceptionalDivisor.subschemeι ≫ (Cn[X,Z]).blowUpπ ≫ (X ⊗ PL).hom) ⟶
            Bl[X ⊗ PL, Cn[X,Z]]) =
        (T ◁ (Over.homMk (Cn[X,Z]).exceptionalDivisor.subschemeι rfl :
          Over.mk ((Cn[X,Z]).exceptionalDivisor.subschemeι ≫ (Cn[X,Z]).blowUpπ ≫ (X ⊗ PL).hom) ⟶
            Bl[X ⊗ PL, Cn[X,Z]])) ≫ lifted.smul at h
      change exAct.smul ≫ masterBlowupExceptionalι X Z =
        (T ◁ masterBlowupExceptionalι X Z) ≫ ((𝟙 T ⊗ₘ eW.inv) ≫ lifted.smul ≫ eW.hom)
      rw [hji, ← Category.assoc, h, MonoidalCategory.tensorHom_def,
        MonoidalCategory.id_whiskerRight, Category.id_comp, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, Iso.hom_inv_id,
        Category.comp_id] }⟩

end HodgeAtoms
