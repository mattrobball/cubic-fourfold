module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.lifted_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import Hironaka.Scheme.BlowUp.Glue.Global
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
public import TauCeti.CategoryTheory.Discrete.Basic
public import TauCeti.CategoryTheory.EquivalenceRelation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_exceptional_divisor_is_effective_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_chart_generation_ratios
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_rees_quotient_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_normal_normalized_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_normal_equivariant_data

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf FiniteLocallyFreeSheaf)
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "pback" => Scheme.Modules.pullback

-- The linearization of the dual uses the inverse of the original action on sheaves.
local notation "dualMap[" f "," X "]" =>
  NatTrans.app (MonoidalClosed.pre f) (𝟙_ (Scheme.Modules X))
set_option maxHeartbeats 250000 in
/-- The lift on the blowup induces the action on the exceptional divisor. The
degree-one Rees quotient fixes its projective identification and the restriction
of the exceptional ideal, and the two inclusions fix the untwisted linearizations. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line"]
theorem equivariant_exceptional_normal_line
    (X : Over S) (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (Z : X.left.IdealSheafData)
    [ConnectedSpace Z.subscheme] [Smooth (Z.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : Z.subscheme, Order.coheight z = 0 →
      Order.coheight (Z.subschemeι z) = r) :
    let lattice := TauCeti.SplitTorus.characterGroup (Fin 1)
    let Rχ := CommRingCat.of (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ)))
    let torusSpec : (T).left ⟶ Spec Rχ :=
      eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ lattice)
    let invCharacter : Γ((T).left, ⊤) :=
      torusSpec.appTop ((Scheme.ΓSpecIso Rχ).inv
        (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-1 : ℤ))) (1 : ℂ)))
    let P : Over S := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
    let Y := X ⊗ P
    let fZ := Z.subschemeι ≫ X.hom
    let Zover : Over S := Over.mk fZ
    let zero := scalingActionEndpoint (B := S) (0 : Fin 2)
    let i : Zover ⊗ 𝟙_ (Over S) ⟶ Y := Over.homMk Z.subschemeι rfl ⊗ₘ zero
    let I := i.left.ker
    let W : Over S := Over.mk (I.blowUpπ ≫ Y.hom)
    let φ : W ⟶ Y := Over.homMk I.blowUpπ rfl
    letI : ModObj T Y :=
      projectiveLineScalingProductAction X (projectiveLineChartAction (k := ℂ) (index := Fin 1))
    let lift := liftedActionOnZeroSectionBlowup X hX Z r hr hcodim
    letI : ModObj T W := Classical.choose lift.2
    let J := I.exceptionalDivisor
    let j := J.subschemeι
    let fD := j ≫ W.hom
    let D : Over S := Over.mk fD
    let aW := (ModObj.smul (M := T) (X := W)).left
    let qW := (snd T W).left
    schemeTheoreticInvarianceOfZeroSectionCenter X hX Z r hr
      (coheight_subscheme_add_codimension X hX Z r hcodim) ∧
    IsModHom T φ ∧
    (∀ (U : Y.left.affineOpens) (m : I.ideal U),
      let R := Γ(Y.left, U)
      let A := affineBlowUpAlgebra (I.ideal U) m
      let chart := Scheme.IdealSheafData.blowUp.chart I U m
      let g := affineBlowUp.chartGenerator (I.ideal U) m
      (J.comap chart).ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {g} ∧
      g ∈ nonZeroDivisors Γ(Spec (.of A), ⊤) ∧
      ∀ n : I.ideal U,
        algebraMap R A n = algebraMap R A m * affineBlowUpAlgebra.ratio (I.ideal U) m n ∧
        affineBlowUp.chart (I.ideal U) m ⁻¹ᵁ
          (affineBlowUp.chart (I.ideal U) n).opensRange =
            PrimeSpectrum.basicOpen (affineBlowUpAlgebra.ratio (I.ideal U) m n)) ∧
    (∀ U : Y.left.affineOpens,
      let u := Scheme.IdealSheafData.blowUp.ι I U
      let f := u ≫ I.blowUpπ
      let q := (pullbackComp u I.blowUpπ).inv.app I.sheaf ≫
        (pback u).map (I.pullbackSheafHom I.blowUpπ)
      ∃ (hU : (⊤ : (affineBlowUp (I.ideal U)).Opens) ≤ f ⁻¹ᵁ U.1)
          (e : (pback u).obj J.sheaf ≅ Proj.twistingSheaf (reesAlgebra.grading (I.ideal U)) 1),
        ∀ m : I.ideal U,
          let s := I.sectionMk (U := U.1) m.1 ((I.sections_eq_ideal U).symm ▸ m.2)
          (q ≫ e.hom).app ⊤ (f.pullbackSectionsLE I.sheaf U.1 ⊤ hU s) =
            Proj.toTwistingSheaf (reesAlgebra.grading (I.ideal U)) (j := 1) rfl ⊤
              ⟨reesAlgebra.degreeOne (I := I.ideal U) m, reesAlgebra.degreeOne_mem m⟩) ∧
    ∃ (hJ : J.IsEffectiveCartier) (eZ : I.subscheme ≅ Z.subscheme)
      (hx : I.subschemeι ≫ (fst X P).left = eZ.hom ≫ Z.subschemeι)
      (ht : I.subschemeι ≫ (snd X P).left = (eZ.hom ≫ fZ) ≫ zero.left),
      let L := hJ.toInvertibleSheaf
      let C : Scheme.Modules _ := (Scheme.Hom.conormal Z.subschemeι).obj
      let N : Z.subscheme.Modules := SheafOfModules.dual C
      let O := 𝟙_ Z.subscheme.Modules
      let E := N ⊞ O
      let inN : N ⟶ E := biprod.inl
      let inO : O ⟶ E := biprod.inr
      let G : Z.subscheme.Modules := SheafOfModules.dual E
      ∃ (hC : Scheme.Modules.isFiniteLocallyFree _ C)
        (hE : Scheme.Modules.isFiniteLocallyFree _ E)
        (hrank : ∀ x : Z.subscheme, ∃ U : Z.subscheme.Opens,
          x ∈ U ∧ Nonempty ((restrictFunctor U.ι).obj E ≅ SheafOfModules.free (Fin (r + 1)))),
        let c : FiniteLocallyFreeSheaf Z.subscheme := ⟨C, hC⟩
        letI : G.IsQuasicoherent :=
          letI : G.IsLocallyFree :=
            (FiniteLocallyFreeSheaf.dual (⟨E, hE⟩ : FiniteLocallyFreeSheaf Z.subscheme)).property.1
          inferInstance
        let bundle := G.projectiveBundle
        let p := G.projectiveBundleπ
        let Eflf : FiniteLocallyFreeSheaf Z.subscheme := ⟨E, hE⟩
        let serreO1 := Stack.schemeTautologicalO1 (Stack.dualQuasicoherent Eflf)
        let serreQ := Stack.schemeDegreeOneQuotient Eflf
        let tline := Stack.schemeTautologicalLine (Stack.dualQuasicoherent Eflf)
        let tlineι := Stack.schemeTautologicalIncl Eflf
        let prod := Over.mk (p ≫ fZ)
        let πC := (I.comapIso I.blowUpπ).hom ≫ pullback.snd I.blowUpπ I.subschemeι
        let πZ := πC ≫ eZ.hom
        ∃ (sq : IsPullback j πC I.blowUpπ I.subschemeι)
          (eHat : J.subscheme ≅ bundle) (hp : eHat.hom ≫ p = πZ)
          (split : (pback eZ.hom).obj G ≅ (Scheme.Hom.conormal I.subschemeι).obj),
          (pback eZ.hom).map (c.evalIso.hom.hom ≫ dualMap[biprod.fst (X := N) (Y := O), Z.subscheme]) ≫
            split.hom = Stack.conormalSquareMap hx ∧
          (let x0 := MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)
           let x1 := MvPolynomial.X (R := ULift.{0} ℤ) (1 : Fin 2)
           let h0 := MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)
           let h1 := MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (1 : Fin 2)
           let R0 := CommRingCat.of (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) x0)
           let ι0 := Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) x0 h0 Nat.zero_lt_one
           let P0 := pullback (terminal.from S) (terminal.from (Spec R0))
           let b0 : P0 ⟶ Spec R0 := pullback.snd _ _
           let a0 : P0 ⟶ P.left :=
             pullback.lift (pullback.fst _ _) (b0 ≫ ι0) (terminal.hom_ext _ _)
           let t := b0.appTop ((Scheme.ΓSpecIso R0).inv
             (HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) h0 1 x1 h1))
           ∃ (z0 : S ⟶ P0) (hz0cl : IsClosedImmersion z0) (hz0 : z0 ≫ a0 = zero.left)
             (hm : t ∈ z0.ker.sections ⊤),
             letI := hz0cl
             ∃ (u0 : 𝟙_ (Scheme.Modules S) ⟶ z0.conormal.obj),
             u0.app ⊤ (1 : Γ(S, ⊤)) =
               Scheme.Modules.Hom.app z0.conormalObjIsoPullbackKer.inv ⊤
                 (z0.pullbackSectionsLE z0.ker.sheaf ⊤ ⊤ le_top (z0.ker.sectionMk t hm)) ∧
             ∃ (hzcl : IsClosedImmersion zero.left),
               letI := hzcl
               ∃ (u : 𝟙_ (Scheme.Modules S) ⟶ (Scheme.Hom.conormal zero.left).obj),
               (u ≫ (pullbackId S).inv.app _ ≫ Stack.conormalSquareMap
                 (i := zero.left) (i' := z0) (q := a0) (h := 𝟙 S)
                 (hz0.trans (Category.id_comp _).symm) = u0) ∧
               (pback eZ.hom).map (dualMap[biprod.snd (X := N) (Y := O), Z.subscheme]) ≫
                 split.hom =
                 (pback eZ.hom).map ((λ_ (SheafOfModules.dual O)).inv ≫
                   (CategoryTheory.ihom.ev O).app O) ≫
                 (pullbackObjUnitIso eZ.hom).hom ≫
                 (pullbackObjUnitIso (eZ.hom ≫ fZ)).inv ≫
                 (pback (eZ.hom ≫ fZ)).map u ≫ Stack.conormalSquareMap ht) ∧
          ∃ (actD : ModObj T D) (actP : ModObj T prod),
            letI : ModObj T D := actD
            letI : ModObj T prod := actP
            let iD : D ⟶ W := Over.homMk j rfl
            let aD := (ModObj.smul (M := T) (X := D)).left
            let qD := (snd T D).left
            let tJ := (T ◁ iD).left
            let θ := eHat.hom ≫ p
            -- Linearizations send the fiber over a·x back to the fiber over x.
            let invWeight : Γ((T ⊗ D).left, ⊤) := (fst T D).left.appTop invCharacter
            ∃ (he : eHat.hom ≫ prod.hom = fD)
              (ha : aD ≫ j = tJ ≫ aW) (hq : qD ≫ j = tJ ≫ qW)
              (hbase : aD ≫ θ = qD ≫ θ),
              IsModHom T iD ∧ IsModHom T (Over.homMk (U := D) (V := prod) eHat.hom he) ∧
              let M := (InvertibleSheaf.pullback j).obj L
              let A := (InvertibleSheaf.pullback eHat.hom).obj serreO1
              let B := (InvertibleSheaf.pullback eHat.hom).obj tline
              let K := (InvertibleSheaf.pullback j).obj L.dual
              let inclusion : B.obj ⟶ (pback θ).obj E :=
                eqToHom (InvertibleSheaf.pullback_obj_obj eHat.hom tline) ≫
                  (pback eHat.hom).map tlineι ≫ (pullbackComp eHat.hom p).hom.app E
              let reesQuot : (pback πZ).obj G ⟶ M.obj := (pullbackComp πC eZ.hom).inv.app G ≫
                (pback πC).map split.hom ≫
                @Stack.conormalCartesianMap _ _ _ _ I.subschemeι j πC I.blowUpπ
                  (inferInstanceAs (IsClosedImmersion I.subschemeι))
                  (inferInstanceAs (IsClosedImmersion J.subschemeι)) sq ≫
                (Scheme.Hom.conormalObjIsoPullbackKer J.subschemeι).hom ≫
                (pback j).map (eqToHom ((congrArg Scheme.IdealSheafData.sheaf
                  J.ker_subschemeι).trans hJ.toInvertibleSheaf_obj.symm))
              let idealInclusion : L.obj ⟶ 𝟙_ W.left.Modules :=
                eqToHom hJ.toInvertibleSheaf_obj ≫ J.sheafι
              let serreQuot : (pback πZ).obj G ⟶ A.obj := (pullbackCongr hp.symm).hom.app G ≫
                (pullbackComp eHat.hom p).inv.app G ≫ (pback eHat.hom).map serreQ
              ∃ (iso : M.obj ≅ A.obj)
                (linW : @CoherentLinearizationGeneral S T inferInstance W.left W.hom (Classical.choose lift.2) L.obj)
                (linM : @CoherentLinearizationGeneral S T inferInstance J.subscheme fD actD M.obj)
                (linA : @CoherentLinearizationGeneral S T inferInstance J.subscheme fD actD A.obj)
                (linB : @CoherentLinearizationGeneral S T inferInstance J.subscheme fD actD B.obj)
                (linK : @CoherentLinearizationGeneral S T inferInstance J.subscheme fD actD K.obj)
                (linE : @CoherentLinearizationGeneral S T inferInstance J.subscheme fD actD ((pback θ).obj E)),
                let linWIso := @CoherentLinearizationGeneral.pullbackIso S T inferInstance
                  W.left W.hom (Classical.choose lift.2) L.obj linW
                Epi reesQuot ∧ reesQuot ≫ iso.hom = serreQuot ∧
                linWIso.hom ≫ (pback qW).map idealInclusion ≫ (pullbackObjUnitIso qW).hom =
                  (pback aW).map idealInclusion ≫ (pullbackObjUnitIso aW).hom ∧
                linM.pullbackIso.hom = (pullbackComp aD j).hom.app L.obj ≫
                  (pullbackCongr ha).hom.app L.obj ≫ (pullbackComp tJ aW).inv.app L.obj ≫
                  (pback tJ).map linWIso.hom ≫ (pullbackComp tJ qW).hom.app L.obj ≫
                  (pullbackCongr hq.symm).hom.app L.obj ≫ (pullbackComp qD j).inv.app L.obj ∧
                (pback aD).map inclusion ≫ linE.pullbackIso.hom = linB.pullbackIso.hom ≫ (pback qD).map inclusion ∧
                (let compare (F : Z.subscheme.Modules) :
                    (pback aD).obj ((pback θ).obj F) ⟶ (pback qD).obj ((pback θ).obj F) :=
                   (pullbackComp aD θ).hom.app F ≫ (pullbackCongr hbase).hom.app F ≫
                     (pullbackComp qD θ).inv.app F
                 let jN := (pback θ).map inN
                 let jO := (pback θ).map inO
                 let weightOneInverse := Scheme.Modules.globalSectionsSmul
                   ((pback qD).obj ((pback θ).obj O)) invWeight
                 (pback aD).map jN ≫ linE.pullbackIso.hom = compare N ≫ (pback qD).map jN ∧
                 (pback aD).map jO ≫ linE.pullbackIso.hom =
                   compare O ≫ weightOneInverse ≫ (pback qD).map jO) ∧
                (pback aD).map iso.hom ≫ linA.pullbackIso.hom = linM.pullbackIso.hom ≫ (pback qD).map iso.hom ∧
                (let dualCompare {U V : Scheme} (f : U ⟶ V) (Q : InvertibleSheaf V) :
                    (pback f).obj (SheafOfModules.dual Q.obj) ≅
                      SheafOfModules.dual ((pback f).obj Q.obj) :=
                   let Qf := (InvertibleSheaf.toFiniteLocallyFree V).obj Q
                   eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f Qf.dual).symm ≪≫
                     (Scheme.Modules.isFiniteLocallyFree U).ι.mapIso
                       (FiniteLocallyFreeSheaf.pullbackDualIso f Qf) ≪≫
                     eqToIso (congrArg SheafOfModules.dual
                       (FiniteLocallyFreeSheaf.pullback_obj_obj f Qf))
                 let dK : K.obj ≅ SheafOfModules.dual M.obj :=
                   eqToIso (InvertibleSheaf.pullback_obj_obj j L.dual) ≪≫
                     (pback j).mapIso (eqToIso (InvertibleSheaf.dual_obj L)) ≪≫ dualCompare j L
                 let dB : B.obj ≅ SheafOfModules.dual A.obj :=
                   eqToIso (InvertibleSheaf.pullback_obj_obj eHat.hom tline) ≪≫
                     (pback eHat.hom).mapIso (eqToIso (InvertibleSheaf.dual_obj serreO1)) ≪≫
                     dualCompare eHat.hom serreO1
                 let isoN := dK.hom ≫ dualMap[iso.inv, J.subscheme] ≫ dB.inv
                 ((pback aD).map dK.hom ≫ (dualCompare aD M).hom) ≫
                     dualMap[linM.pullbackIso.inv, (T ⊗ D).left] =
                   linK.pullbackIso.hom ≫ (pback qD).map dK.hom ≫ (dualCompare qD M).hom ∧
                 ((pback aD).map dB.hom ≫ (dualCompare aD A).hom) ≫
                     dualMap[linA.pullbackIso.inv, (T ⊗ D).left] =
                   linB.pullbackIso.hom ≫ (pback qD).map dB.hom ≫ (dualCompare qD A).hom ∧
                 IsIso isoN ∧
                 (pback aD).map isoN ≫ linB.pullbackIso.hom = linK.pullbackIso.hom ≫ (pback qD).map isoN) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  · exact (liftedActionOnZeroSectionBlowup X hX Z r hr hcodim).1
  · exact Classical.choose_spec (liftedActionOnZeroSectionBlowup X hX Z r hr hcodim).2
  · intro U m
    exact exceptional_chart_generation_ratios _ U m
  · intro U
    exact exceptional_rees_quotient_affine _ U
  · obtain ⟨eZ, hx, ht, hC, hE, hrank, sq, eHat, hp, split, hsplit1, htime, hNorm⟩ :=
      exceptional_normal_normalized_geometry X hX Z r hr hcodim
        (blowupExceptionalDivisor_isEffectiveCartier _)
    refine ⟨blowupExceptionalDivisor_isEffectiveCartier _, eZ, hx, ht, hC, hE, hrank,
      sq, eHat, hp, split, hsplit1, htime, ?_⟩
    exact exceptional_normal_equivariant_data X hX Z r hr hcodim
      (blowupExceptionalDivisor_isEffectiveCartier _) eZ hx ht hC hE hrank sq eHat hp split
      hsplit1 htime hNorm

end HodgeAtoms
