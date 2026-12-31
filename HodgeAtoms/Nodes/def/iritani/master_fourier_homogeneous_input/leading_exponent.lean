module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.fixed_component_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.exceptional_cone_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.pushforward_exceptional_pair_determines_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing.api
import Hironaka.Resolution.Algebraic.Kol07.Thm36.RelativeDimensionConstancy
import Oka.AlgebraicGeometry.Modules.Tilde
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

public noncomputable section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj TensorProduct Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

/-- The blowup Fourier Novikov exponent map lands in the blowup chamber cone `Ct`
and has trivial kernel on effective classes. -/
theorem masterFourierNovikovExponents_blowup_mem_ct
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : IsProjective X.over.hom := X.projective
    let lat := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice
      ℂ X.over I r hr codimension _ g
    let Ct := lat.2.1.2.2
    let ex := masterFourierNovikovExponents X I r hr codimension g
    (∀ d, ex.2.1 d ∈ Ct) ∧ (∀ d, ex.2.1 d = 0 → d = 0) ∧ ex.2.1 0 = 0 := by
  classical
  dsimp only
  haveI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  haveI : Smooth X.over.hom := X.smooth
  haveI : IsProjective X.over.hom := X.projective
  let lat := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice
    ℂ X.over I r hr codimension _ g
  let QW := lat.2.1.1
  let Ct := lat.2.1.2.2
  let Xt := smoothCenterBlowupVariety X I r hr codimension
  let ex := masterFourierNovikovExponents X I r hr codimension g
  have : IsProper I.blowUpπ := by
    have := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  have : IsProper Bl[X.over,I].hom := inferInstanceAs (IsProper (I.blowUpπ ≫ X.over.hom))
  let XP1 : Over S := X.over ⊗ Pline
  have : IsProper (fst X.over Pline).left := by
    change IsProper (Limits.pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) S))
    infer_instance
  have : IsProper XP1.hom := by
    rw [← Over.w (fst X.over Pline)]
    infer_instance
  have : IsProper C[X.over,I].blowUpπ := by
    have := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let Wover : Over S := Over.mk (C[X.over,I].blowUpπ ≫ XP1.hom)
  have hWover : IsProper Wover.hom := inferInstanceAs (IsProper (C[X.over,I].blowUpπ ≫ XP1.hom))
  let infW : X.over ⟶ Wover :=
    Over.homMk (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X.over I)) (by
      change (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X.over I)) ≫
        C[X.over,I].blowUpπ ≫ (X.over ⊗ Pline).hom = X.over.hom
      rw [Category.assoc, ← Category.assoc (eqToHom _), ← masterBlowupBlowdown_left, ← masterBlowup_hom]
      exact Over.w g.infinityComponent)
  let spW : Bl[X.over,I] ⟶ Wover :=
    Over.homMk (g.special.left ≫ eqToHom (masterBlowup_left X.over I)) (by
      change (g.special.left ≫ eqToHom (masterBlowup_left X.over I)) ≫
        C[X.over,I].blowUpπ ≫ (X.over ⊗ Pline).hom = Bl[X.over,I].hom
      rw [Category.assoc, ← Category.assoc (eqToHom _), ← masterBlowupBlowdown_left, ← masterBlowup_hom]
      exact Over.w g.special)
  have : IsProper infW.left := by
    have : IsProper (infW.left ≫ Wover.hom) := by
      rw [show infW.left ≫ Wover.hom = X.over.hom from Over.w infW]
      infer_instance
    exact IsProper.of_comp infW.left Wover.hom
  have : IsProper spW.left := by
    have : IsProper (spW.left ≫ Wover.hom) := by
      rw [show spW.left ≫ Wover.hom = Bl[X.over,I].hom from Over.w spW]
      infer_instance
    exact IsProper.of_comp spW.left Wover.hom
  let phiPush := HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.properNumericalCurvePushforward
    I.blowUpπ (rfl : I.blowUpπ ≫ X.over.hom = Bl[X.over,I].hom)
  let excDegree := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.degreeOnNumericalQuotient
    Bl[X.over,I].hom g.ordinaryCartier.toInvertibleSheaf.dual
  obtain ⟨hcX, hcXt⟩ := kirwanFixedComponentCoordinates X.over I r hr codimension
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
  obtain ⟨jXt, hjXt, hjXt_inj, _, _, hjXt_mem⟩ := exceptionalConeCoordinates QW phiPush excDegree
  have hex_eq : ∀ d : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses Xt.structureMap,
      ex.2.1 d = jXt d.val := by
    intro d
    exact (masterFourierNovikovExponents_blowup_apply X I r hr codimension g d).trans (hjXt d.val).symm
  have hex_mem : ∀ d, ex.2.1 d ∈ Ct := fun d => by
    rw [hex_eq d]
    refine hjXt_mem d.val ⟨fun _ => ?_, fun _ => ?_⟩
    · rw [← hcXt d.val]
      exact ⟨_, SourceMapInjective.properPushforward_mem_effective spW.left (Over.w spW) d.property, rfl⟩
    · rw [← hcX (phiPush d.val)]
      exact ⟨_, SourceMapInjective.properPushforward_mem_effective infW.left (Over.w infW)
        (SourceMapInjective.properPushforward_mem_effective I.blowUpπ rfl d.property), rfl⟩
  have hpair : Function.Injective (fun x => (phiPush x, excDegree x)) := by
    obtain ⟨n, hn⟩ := Hironaka.Resolution.exists_smoothOfRelativeDimension_of_irreducibleSpace X.over.hom
    have : SmoothOfRelativeDimension n X.over.hom := hn
    have : SmoothOfRelativeDimension n X.structureMap := hn
    have : Smooth (I.subschemeι ≫ X.structureMap) := inferInstanceAs (Smooth (I.subschemeι ≫ X.over.hom))
    have hclosed_dim : ∀ z : I.subscheme, IsClosed ({z} : Set I.subscheme) →
        ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧ m + r = n := by
      intro z hz
      obtain ⟨m, hm, hmr⟩ := codimension z
      have hzX : IsClosed ({I.subschemeι z} : Set X.over.left) := by
        simpa using I.subschemeι.isClosedEmbedding.isClosedMap {z} hz
      have hcoX : Order.coheight (I.subschemeι z) = (n : ℕ∞) :=
        coheight_eq_of_isClosed_of_smoothOfRelativeDimension (f := X.over.hom) hzX
      exact ⟨m, hm, Nat.cast_injective (hmr.trans hcoX)⟩
    have hrn : r ≤ n := by
      have : JacobsonSpace I.subscheme := LocallyOfFiniteType.jacobsonSpace (I.subschemeι ≫ X.over.hom)
      obtain ⟨z, _, hz⟩ := (jacobsonSpace_iff_locallyClosed.mp ‹JacobsonSpace I.subscheme›)
        Set.univ Set.univ_nonempty isClosed_univ.isLocallyClosed
      obtain ⟨m, _, hmr⟩ := hclosed_dim z hz
      omega
    have : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom) := by
      rw [smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq]
      refine ⟨inferInstance, fun z hz => ?_⟩
      obtain ⟨m, hm, hmr⟩ := hclosed_dim z hz
      have hmn : m = n - r := by omega
      rw [ringKrullDim_stalk_eq_coheight, ← hm, hmn]
      rfl
    have : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.structureMap) :=
      inferInstanceAs (SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom))
    have hZ : SmoothConnectedClosedSubvariety X.structureMap I.subschemeι (I.subschemeι ≫ X.structureMap) :=
      ⟨inferInstance, inferInstance, ⟨⟩, inferInstance, inferInstance, ⟨⟩, inferInstance, rfl,
        inferInstance, inferInstance⟩
    have hbase := pushforwardExceptionalPairDeterminesClass X n r I hZ hr hrn
    let Dexc := I.exceptionalDivisor
    let L₁ : InvertibleSheaf Bl[X.over,I].left := g.ordinaryCartier.toInvertibleSheaf.dual
    let L₂ : InvertibleSheaf Bl[X.over,I].left :=
      «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
        Dexc ((Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible Dexc).mpr
          (Scheme.IdealSheafData.blowUp.isInvertible_comap_π I))
    have hdeg : excDegree = HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.degreeOnNumericalQuotient Bl[X.over,I].hom L₂ := by
      let homIdeal : Dexc.sheaf ⟶ Dexc.toModules :=
        { val :=
            { app := fun U => ModuleCat.ofHom
                { toFun := fun s =>
                    ⟨Scheme.Modules.Hom.app Dexc.sheafι U.unop s,
                      fun V hV => Dexc.map_mem_ideal (Dexc.sheafι_app_mem U.unop s) V (homOfLE hV)⟩
                  map_add' := fun x y => Subtype.ext (map_add (Dexc.sheafι.val.app U).hom x y)
                  map_smul' := fun c x => Subtype.ext (map_smul (Dexc.sheafι.val.app U).hom c x) }
              naturality := fun f => ConcreteCategory.hom_ext _ _ fun s =>
                Subtype.ext (Dexc.sheafι_app_map f.unop s) } }
      let invIdeal : Dexc.toModules ⟶ Dexc.sheaf :=
        Dexc.sheafLift ⟨Dexc.toSubmodule.ι⟩
          (fun _ s => Dexc.mem_sections_of_forall_affineOpens (fun V i => s.2 V i.le))
      let eIdeal : Dexc.sheaf ≅ Dexc.toModules :=
        { hom := homIdeal
          inv := invIdeal
          hom_inv_id := by
            refine (cancel_mono Dexc.sheafι).mp ?_
            calc (homIdeal ≫ invIdeal) ≫ Dexc.sheafι
                = homIdeal ≫ (invIdeal ≫ Dexc.sheafι) := Category.assoc homIdeal invIdeal Dexc.sheafι
              _ = homIdeal ≫ ⟨Dexc.toSubmodule.ι⟩ :=
                  congrArg (homIdeal ≫ ·)
                    (Dexc.sheafLift_ι (φ := (⟨Dexc.toSubmodule.ι⟩ : Dexc.toModules ⟶ _))
                      (fun _ t => Dexc.mem_sections_of_forall_affineOpens (fun V i => t.2 V i.le)))
              _ = Dexc.sheafι :=
                  Scheme.Modules.hom_ext _ _ fun U => ConcreteCategory.hom_ext _ _ fun s => rfl
              _ = 𝟙 Dexc.sheaf ≫ Dexc.sheafι := (Category.id_comp Dexc.sheafι).symm
          inv_hom_id := by
            refine Scheme.Modules.hom_ext _ _ fun U => ConcreteCategory.hom_ext _ _ fun s =>
              Subtype.ext ?_
            exact congrArg (fun φ => Scheme.Modules.Hom.app φ U s)
              (Dexc.sheafLift_ι (φ := (⟨Dexc.toSubmodule.ι⟩ : Dexc.toModules ⟶ _))
                (fun _ t => Dexc.mem_sections_of_forall_affineOpens (fun V i => t.2 V i.le))) }
      let eObj : L₁.obj ≅ L₂.obj :=
        eqToIso (by
          rw [InvertibleSheaf.dual_obj, Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]
          rfl) ≪≫ SheafOfModules.dualIso (R := Bl[X.over,I].left.sheaf) eIdeal
      let eIso : L₁ ≅ L₂ := ObjectProperty.isoMk _ eObj
      have hpairEq :
          HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing Bl[X.over,I].hom L₁ =
          HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing Bl[X.over,I].hom L₂ := by
        rw [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing_eq,
          HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing_eq]
        dsimp only
        congr 1; congr 1
        funext x
        exact @InvertibleSheaf.eulerDegree_congr ℂ _ _
          (Classical.choose (Classical.choose_spec
            (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.exists_integral_curve_representative Bl[X.over,I].hom x.1 x.2)))
          _ _
          ((SheafOfModules.isInvertible _).ι.mapIso ((InvertibleSheaf.pullback _).mapIso eIso))
      ext x
      exact congrArg (fun f => f x) hpairEq
    rw [hdeg]
    exact hbase
  have hex_eq_zero : ∀ d, ex.2.1 d = 0 → d = 0 := by
    intro d hd
    apply Subtype.ext
    apply hjXt_inj hpair
    change jXt d.val = jXt 0
    rw [← hex_eq d, hd, map_zero]
  have hex_zero : ex.2.1 0 = 0 := by
    rw [hex_eq 0]; exact map_zero jXt
  exact ⟨hex_mem, hex_eq_zero, hex_zero⟩

end HodgeAtoms
