module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Hironaka.Scheme.BlowUp.Defs
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.ordinary_exceptional_hyperplane_identity.required_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_taut.scheme_tautological_core
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotientEqQuasicoherent
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.scheme_tautological_quotient_epi
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.Rank

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "D[" X "," I "]" =>
  Over.mk ((I).exceptionalDivisor.subschemeι ≫ (Bl[X,I]).hom)

/-- On the exceptional divisor `D` of the blowup, the line `O_X̃(D)|_D` (the dual of the
restricted exceptional ideal) is a subbundle of the pullback of the normal bundle `N_{Z/X}`. -/
@[blueprint "exceptional_normal_line_inclusion"]
theorem exceptional_normal_line_inclusion
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (hC : I.exceptionalDivisor.IsEffectiveCartier) :
    ∃ E : FiniteLocallyFreeSheaf.FixedRank (Z[X,I]).left r,
      Nonempty (E.obj.obj ≅ SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj) ∧
      ∃ (M : InvertibleSheaf (D[X,I]).left)
        (ι : (InvertibleSheaf.dual M).obj ⟶
          (Scheme.Modules.pullback (masterExceptionalProj X I).left).obj E.obj.obj),
        (∀ x : Spec (CommRingCat.of ℂ) ⟶ (D[X,I]).left,
          Mono ((Scheme.Modules.pullback x).map ι)) ∧
        Nonempty (M.obj ≅
          ((InvertibleSheaf.pullback I.exceptionalDivisor.subschemeι).obj
            hC.toInvertibleSheaf).obj) := by
  obtain ⟨hCart, hj, hE, hIqc, hCqc, eK, -, e, -, -, hCflf, eB, -, hN, hrank, hDD, φ, -, hφπ,
    -, qI, -, α, -, β, -⟩ := ordinary_exceptional_hyperplane_required_data I X.hom
      (I.subschemeι ≫ X.hom) rfl r hr hcodim
  letI := hIqc
  letI := hCqc
  letI := hDD
  let πD : I.exceptionalDivisor.subscheme ⟶ I.subscheme := (masterExceptionalProj X I).left
  let Cf : FiniteLocallyFreeSheaf I.subscheme := ⟨(Scheme.Hom.conormal I.subschemeι).obj, hCflf⟩
  let EN : FiniteLocallyFreeSheaf I.subscheme :=
    ⟨SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj, hN⟩
  have hEN : FiniteLocallyFreeSheaf.isConstantRank I.subscheme r EN := by
    refine (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).2 fun z => ?_
    obtain ⟨U, hzU, ⟨i⟩⟩ := hrank z
    have h1 := FiniteLocallyFreeSheaf.rank_pullback_apply U.ι EN ⟨z, hzU⟩
    have i' : ((FiniteLocallyFreeSheaf.pullback U.ι).obj EN).obj ≅
        (FiniteLocallyFreeSheaf.free U.toScheme (Fin r)).obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj U.ι EN) ≪≫
        (Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app EN.obj ≪≫ i ≪≫
        eqToIso (FiniteLocallyFreeSheaf.free_obj U.toScheme (Fin r)).symm
    have h2 := congrArg (fun q : LocallyConstant U.toScheme ℕ => q ⟨z, hzU⟩)
      (FiniteLocallyFreeSheaf.rank_eq_of_iso i')
    exact h1.symm.trans (h2.trans
      ((FiniteLocallyFreeSheaf.rank_free_apply (Fin r) _).trans (Nat.card_fin r)))
  let E : FiniteLocallyFreeSheaf.FixedRank I.subscheme r := ⟨EN, hEN⟩
  let O1 := Stack.schemeTautologicalO1 (Stack.dualQuasicoherent EN)
  let M : InvertibleSheaf I.exceptionalDivisor.subscheme :=
    (InvertibleSheaf.pullback (e.hom ≫ φ.hom)).obj O1
  let DD : I.subscheme.Modules :=
    SheafOfModules.dual (SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj)
  let t : (Scheme.Modules.pullback πD).obj Cf.obj ⟶ M.obj :=
    (Scheme.Modules.pullback πD).map eB.hom ≫
      (Scheme.Modules.pullbackCongr hφπ.symm).hom.app DD ≫
      (Scheme.Modules.pullbackComp (e.hom ≫ φ.hom) DD.projectiveBundleπ).inv.app DD ≫
      (Scheme.Modules.pullback (e.hom ≫ φ.hom)).map (Stack.schemeDegreeOneQuotient EN) ≫
      eqToHom (InvertibleSheaf.pullback_obj_obj (e.hom ≫ φ.hom) O1).symm
  have ht : Epi t := by
    have hq : Epi (Stack.schemeDegreeOneQuotient EN) := by
      rw [Stack.schemeDegreeOneQuotient_eq_quasicoherent]
      exact Stack.schemeTautologicalQuotient_epi _
    have : (Scheme.Modules.pullback (e.hom ≫ φ.hom)).PreservesEpimorphisms :=
      Functor.preservesEpimorphisms_of_adjunction
        (Scheme.Modules.pullbackPushforwardAdjunction _)
    have : (Scheme.Modules.pullback πD).PreservesEpimorphisms :=
      Functor.preservesEpimorphisms_of_adjunction
        (Scheme.Modules.pullbackPushforwardAdjunction _)
    dsimp only [t]
    refine epi_comp' ?_ (epi_comp' ?_ (epi_comp' ?_ (epi_comp' ?_ inferInstance)))
    · exact inferInstanceAs (Epi ((Scheme.Modules.pullback πD).mapIso eB).hom)
    · exact inferInstanceAs (Epi ((Scheme.Modules.pullbackCongr hφπ.symm).app DD).hom)
    · exact inferInstanceAs (Epi ((Scheme.Modules.pullbackComp (e.hom ≫ φ.hom)
        DD.projectiveBundleπ).app DD).inv)
    · exact @Functor.PreservesEpimorphisms.preserves _ _ _ _
        (Scheme.Modules.pullback (e.hom ≫ φ.hom)) (by assumption) _ _
        (Stack.schemeDegreeOneQuotient EN) hq
  let A := (FiniteLocallyFreeSheaf.pullback πD).obj Cf
  let B := (InvertibleSheaf.toFiniteLocallyFree I.exceptionalDivisor.subscheme).obj M
  have hB : B.obj = M.obj := rfl
  let q : A ⟶ B :=
    ObjectProperty.homMk (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj πD Cf) ≫ t ≫
      eqToHom hB.symm)
  have : Epi q.hom := by
    dsimp only [q]
    exact epi_comp' inferInstance (epi_comp' ht inferInstance)
  let e₁ : (InvertibleSheaf.dual M).obj ≅ B.dual.obj :=
    eqToIso ((InvertibleSheaf.dual_obj M).trans (FiniteLocallyFreeSheaf.dual_obj B).symm)
  let e₂ : A.dual.obj ≅ (Scheme.Modules.pullback πD).obj E.obj.obj :=
    ((Scheme.Modules.isFiniteLocallyFree _).ι.mapIso
      (FiniteLocallyFreeSheaf.pullbackDualIso πD Cf)).symm ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj πD Cf.dual) ≪≫
      (Scheme.Modules.pullback πD).mapIso (eqToIso (FiniteLocallyFreeSheaf.dual_obj Cf))
  refine ⟨E, ⟨Iso.refl _⟩, M,
    e₁.hom ≫ (FiniteLocallyFreeSheaf.dualFunctor.map q.op).hom ≫ e₂.hom, ?_, ?_⟩
  · intro x
    have hinj := Stack.mono_pullback_dual_app_injective x q e₁ e₂
    apply (SheafOfModules.forget _).mono_of_mono_map
    refine PresheafOfModules.mono_of_injective fun U => ?_
    obtain ⟨U⟩ := U
    by_cases hU : U = ⊤
    · subst hU
      exact hinj
    · have hbot : U = ⊥ := by
        refine le_bot_iff.1 fun y hy => (hU ?_).elim
        refine top_le_iff.1 fun z _ => ?_
        have : Subsingleton (Spec (CommRingCat.of ℂ)) :=
          inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
        rwa [Subsingleton.elim z y]
      subst hbot
      intro a b _
      let N' := (Scheme.Modules.pullback x).obj (InvertibleSheaf.dual M).obj
      have : Subsingleton (N'.presheaf.obj (op ⊥)) :=
        AddCommGrpCat.subsingleton_of_isZero (TopCat.Sheaf.isTerminalOfEqEmpty
          (⟨N'.presheaf, N'.isSheaf⟩ : TopCat.Sheaf Ab _) rfl).isZero
      exact Subsingleton.elim (α := N'.presheaf.obj (op ⊥)) a b
  · refine ⟨(SheafOfModules.isInvertible _).ι.mapIso α.symm ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
      (Scheme.Modules.pullbackCongr hj).app _ ≪≫
      (Scheme.Modules.pullback I.exceptionalDivisor.subschemeι).mapIso (eqToIso ?_) ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj _ _).symm⟩
    rw [Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj,
      Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]
    exact congrArg (fun J : I.blowUp.IdealSheafData => J.sheaf) hE.symm

end HodgeAtoms
