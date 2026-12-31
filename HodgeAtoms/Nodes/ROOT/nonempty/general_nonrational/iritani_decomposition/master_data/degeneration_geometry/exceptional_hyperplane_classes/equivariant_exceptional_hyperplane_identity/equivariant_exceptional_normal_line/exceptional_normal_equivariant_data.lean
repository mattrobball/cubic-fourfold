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

import Hironaka.Scheme.BlowUp.Composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.exceptional_invariance
import HodgeAtoms.Nodes.«def».scheme_theoretic_invariance_of_zero_section_center.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_normal_actions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_normal_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_inclusion_equivariance

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf FiniteLocallyFreeSheaf)
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "pback" => Scheme.Modules.pullback

-- The linearization of the dual uses the inverse of the original action on sheaves.
local notation "dualMap[" f "," X "]" =>
  NatTrans.app (MonoidalClosed.pre f) (𝟙_ (Scheme.Modules X))

/-- The inclusion of the center into the product with the projective line at time zero. -/
local notation "czi[" X ", " Z "]" =>
  ((Over.homMk (U := Over.mk (Scheme.IdealSheafData.subschemeι Z ≫ Over.hom X)) (V := X)
      (Scheme.IdealSheafData.subschemeι Z) rfl ⊗ₘ
    scalingActionEndpoint (B := S) (0 : Fin 2)) :
    Over.mk (Scheme.IdealSheafData.subschemeι Z ≫ Over.hom X) ⊗ 𝟙_ (Over S) ⟶
      X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S))

/-- The ideal of the center. -/
local notation "cI[" X ", " Z "]" => Scheme.Hom.ker (Over.Hom.left (czi[X, Z]))

/-- The blowup of the product along the center, over the base. -/
local notation "cW[" X ", " Z "]" =>
  Over.mk (Scheme.IdealSheafData.blowUpπ (cI[X, Z]) ≫
    Over.hom (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)))

/-- The blowup morphism over the base. -/
local notation "cφ[" X ", " Z "]" =>
  (Over.homMk (U := cW[X, Z]) (V := X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S))
    (Scheme.IdealSheafData.blowUpπ (cI[X, Z])) rfl)

/-- The inline form of the pullback-dual comparison of a line bundle is `flfDualCompare`. -/
private theorem dualCompareInline {U V : Scheme.{0}} (f : U ⟶ V) (Q : InvertibleSheaf V) :
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f
          ((InvertibleSheaf.toFiniteLocallyFree V).obj Q).dual).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree U).ι.mapIso
          (FiniteLocallyFreeSheaf.pullbackDualIso f
            ((InvertibleSheaf.toFiniteLocallyFree V).obj Q)) ≪≫
        eqToIso (congrArg SheafOfModules.dual
          (FiniteLocallyFreeSheaf.pullback_obj_obj f
            ((InvertibleSheaf.toFiniteLocallyFree V).obj Q))) =
      flfDualCompare f ((InvertibleSheaf.toFiniteLocallyFree V).obj Q) :=
  rfl

attribute [local irreducible] AlgebraicGeometry.Scheme.Modules.pullback
  AlgebraicGeometry.Scheme.Modules.pullbackComp AlgebraicGeometry.Scheme.Modules.pullbackCongr
  CategoryTheory.MonoidalClosed.pre in
/-- Equivariant lift of the normalized exceptional geometry. For the fixed
witnesses returned by `exceptional_normal_normalized_geometry` (the center
identification, ranks, pullback square, `eHat` over `Z`, and the conormal
splitting), both splitting equations, and the bundled normalization `hNorm`
(an isomorphism `iso` from `j*J` to `eHat*O(1)` with epi `reesQuot` and
`reesQuot ≫ iso.hom = serreQuot`), the named lifted torus action induces
actions on the exceptional divisor and the projective bundle, equivariance
of the inclusion and of `eHat`, linearizations of the ideal, its dual, the
Serre twist, the tautological line and `E` with the weighted summand
equations, and the final dual comparison — exactly the parent's final
existential block, beginning with `∃ iso` before `linW`. -/
@[blueprint "exceptional_normal_equivariant_data"]
theorem exceptional_normal_equivariant_data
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
    ∀ (hJ : J.IsEffectiveCartier) (eZ : I.subscheme ≅ Z.subscheme)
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
    ∀ (hC : Scheme.Modules.isFiniteLocallyFree _ C)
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
    ∀ (sq : IsPullback j πC I.blowUpπ I.subschemeι)
          (eHat : J.subscheme ≅ bundle) (hp : eHat.hom ≫ p = πZ)
          (split : (pback eZ.hom).obj G ≅ (Scheme.Hom.conormal I.subschemeι).obj),
              let M := (InvertibleSheaf.pullback j).obj L
              let A := (InvertibleSheaf.pullback eHat.hom).obj serreO1
              let reesQuot : (pback πZ).obj G ⟶ M.obj := (pullbackComp πC eZ.hom).inv.app G ≫
                (pback πC).map split.hom ≫
                @Stack.conormalCartesianMap _ _ _ _ I.subschemeι j πC I.blowUpπ
                  (inferInstanceAs (IsClosedImmersion I.subschemeι))
                  (inferInstanceAs (IsClosedImmersion J.subschemeι)) sq ≫
                (Scheme.Hom.conormalObjIsoPullbackKer J.subschemeι).hom ≫
                (pback j).map (eqToHom ((congrArg Scheme.IdealSheafData.sheaf
                  J.ker_subschemeι).trans hJ.toInvertibleSheaf_obj.symm))
              let serreQuot : (pback πZ).obj G ⟶ A.obj := (pullbackCongr hp.symm).hom.app G ≫
                (pullbackComp eHat.hom p).inv.app G ≫ (pback eHat.hom).map serreQ
    ∀ (hsplit1 : (pback eZ.hom).map (c.evalIso.hom.hom ≫ dualMap[biprod.fst (X := N) (Y := O), Z.subscheme]) ≫
        split.hom = Stack.conormalSquareMap hx)
      (htime : (let x0 := MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)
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
                 (pback (eZ.hom ≫ fZ)).map u ≫ Stack.conormalSquareMap ht))
      (hNorm : ∃ (iso : M.obj ≅ A.obj), Epi reesQuot ∧ reesQuot ≫ iso.hom = serreQuot),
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
  refine fun hJ eZ hx ht => ?_
  refine fun hC hE hrank => ?_
  refine fun sq eHat hp split => ?_
  refine fun hsplit1 htime hNorm => ?_
  obtain ⟨actD, actP, he, ha, hq, hbase, hmodD, hmodP, hJinv⟩ :=
    exceptionalNormalActions X hX Z r hr hcodim eZ hx hC hE hJ sq eHat hp ht
  letI := actD
  haveI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  haveI : LocallyOfFiniteType (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom :=
    inferInstanceAs (LocallyOfFiniteType (ProjectiveSpace.toBase (Fin 2) S))
  haveI : IsLocallyNoetherian (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left :=
    (inferInstance : IsLocallyNoetherian (Limits.pullback X.hom
      (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom))
  have hNoethW : IsLocallyNoetherian (cW[X, Z]).left :=
    Scheme.IdealSheafData.blowUp.isLocallyNoetherian (cI[X, Z])
  have hNoethJ : IsLocallyNoetherian (cI[X, Z]).exceptionalDivisor.subscheme :=
    @LocallyOfFiniteType.isLocallyNoetherian _ _
      (cI[X, Z]).exceptionalDivisor.subschemeι _ hNoethW
  haveI := hNoethJ
  obtain ⟨iso, hepiM, hrees⟩ := hNorm
  letI actW : ModObj T (cW[X, Z]) :=
    Classical.choose (liftedActionOnZeroSectionBlowup X hX Z r hr hcodim).2
  letI : ModObj T (Over.mk (cW[X, Z]).hom) := actW
  letI yAct : ModObj T (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)) :=
    projectiveLineScalingProductAction X (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  have hφ' : IsModHom T (cφ[X, Z]) :=
    Classical.choose_spec (liftedActionOnZeroSectionBlowup X hX Z r hr hcodim).2
  have hfac := scalingProduct_factors (X := X) (W := cW[X, Z]) (cφ[X, Z]) (by
    rw [← projectiveLineScalingProductAction_smul]
    exact hφ'.smul_hom)
  obtain ⟨linW, linM, linA, linB, linK, linE, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    exceptionalNormalData (X := X) (pW := (cW[X, Z]).hom)
      (pV := (cI[X, Z]).exceptionalDivisor.subschemeι ≫ (cW[X, Z]).hom)
      (instW := actW) (instV := actD)
      (tJ := (T ◁ Over.homMk (U := Over.mk ((cI[X, Z]).exceptionalDivisor.subschemeι ≫
        (cW[X, Z]).hom)) (V := cW[X, Z]) (cI[X, Z]).exceptionalDivisor.subschemeι rfl).left)
      Z.subschemeι (cI[X, Z]).subschemeι eZ.hom (Z.subschemeι ≫ X.hom)
      (cI[X, Z]).exceptionalDivisor.subschemeι rfl rfl ha hq (cI[X, Z]).blowUpπ
      (cφ[X, Z] ≫ snd X (Over.mk (ProjectiveSpace.toBase (Fin 2) S))) rfl hfac.1 hfac.2 _ sq hx ht
      hE ((Scheme.Modules.isFiniteLocallyFree Z.subscheme).ι.mapIso
        (FiniteLocallyFreeSheaf.evalIso ⟨_, hC⟩)) split.hom hsplit1 eHat.hom hp hbase hJ
      (Scheme.IdealSheafData.ker_subschemeι _) hJinv iso (by as_aux_lemma => exact hrees)
      (FiniteLocallyFreeSheaf.dual ⟨_, hC⟩).property (by as_aux_lemma => exact htime)
  simp only [← dualCompareInline] at h8 h9 h10
  refine ⟨actD, actP, he, ha, hq, hbase, hmodD, hmodP, iso, linW, linM, linA, linB, linK, linE, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · as_aux_lemma => exact hepiM
  · as_aux_lemma => exact hrees
  · as_aux_lemma => exact h1
  · as_aux_lemma => exact h2
  · as_aux_lemma => exact h3
  · as_aux_lemma => exact h4
  · as_aux_lemma => exact h5
  · as_aux_lemma => exact h6
  · as_aux_lemma => exact h7
  · as_aux_lemma => exact h8
  · as_aux_lemma => exact h9
  · as_aux_lemma => exact h10
end HodgeAtoms
