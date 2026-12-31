module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_top_cech_class
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.degreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_space_normalized_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.unitOfIdentity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_top_cech_class.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.strictCechStaircase

public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.strictCechStaircase.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_top_cech_class.hyperplane_leray_connecting
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import Mathlib.Algebra.Homology.ConcreteCategory
import StacksFrontier.Algebra.Homology.DerivedCategory.HomToInjectiveSingle
import TauCeti.CategoryTheory.Limits.Lattice

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule ι_mem_homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp derivedStructureSheaf
  derivedPushforwardCompIso derivedPullbackStructureSheafIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
set_option quotPrecheck false in
local notation "ω[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
set_option quotPrecheck false in
/-- The quotient map of `A` by the ideal of the sequence `r`. -/
local notation "quot[" A ", " r "]" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
  (Ideal.span (Set.range (dotProductEquiv A (Fin _) r)))))
set_option quotPrecheck false in
/-- The closed subscheme of `Spec A` cut out by the sequence `r`. -/
local notation "V[" A ", " r "]" => Spec (CommRingCat.of
  (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin _) r))))

attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor
local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))


open CategoryTheory.Limits TauCeti.CategoryTheory
open AlgebraicGeometry.Scheme.Modules (pushforward pullbackObjUnitIso pullbackPushforwardAdjunction)
local notation "K[" X ", " n "]" => CochainComplex.singleFunctor (Scheme.Modules X) n
local notation "O[" X "]" => SheafOfModules.unit (Scheme.ringCatSheaf X)
local notation "pc[" x "]" =>
  (@Ideal.primeCompl _ _ (HomogeneousIdeal.toIdeal (ProjectiveSpectrum.asHomogeneousIdeal x))
    (ProjectiveSpectrum.isPrime x))

/-- For an exact functor `F` and a chain map `q : F(I) ⟶ J`, the inverse of
`F.mapDerivedCategorySingleFunctor` in degree `k` composes with `F` and the comparison factors to
give the image under `Q` of the corresponding chain map of single complexes. -/
private theorem singleFunctor_inv_app_comp
    {C₁ C₂ : Type*} [Category C₁] [Abelian C₁]
    [Category C₂] [Abelian C₂]
    (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (I : CochainComplex C₁ ℤ) (J : CochainComplex C₂ ℤ)
    (q : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I ⟶ J)
    (k : ℤ) (M : C₁)
    (f : (CochainComplex.singleFunctor C₁ k).obj M ⟶ I) :
    (F.mapDerivedCategorySingleFunctor k).inv.app M ≫
      F.mapDerivedCategory.map (DerivedCategory.Q.map f) ≫
      F.mapDerivedCategoryFactors.hom.app I ≫ DerivedCategory.Q.map q =
    DerivedCategory.Q.map
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) k).inv.app M ≫
        (F.mapHomologicalComplex (ComplexShape.up ℤ)).map f ≫ q) := by
  have hmap_id : F.mapDerivedCategory.map
      (𝟙 ((DerivedCategory.singleFunctor C₁ k).obj M)) =
      𝟙 (F.mapDerivedCategory.obj
        (DerivedCategory.Q.obj ((CochainComplex.singleFunctor C₁ k).obj M))) :=
    F.mapDerivedCategory.map_id _
  rw [F.mapDerivedCategorySingleFunctor_inv_app,
    DerivedCategory.singleFunctorIsoCompQ_hom_app,
    DerivedCategory.singleFunctorIsoCompQ_inv_app,
    Category.id_comp, hmap_id]
  simp only [Category.comp_id]
  simp only [Category.assoc]
  have hnat := F.mapDerivedCategoryFactors_hom_naturality_assoc f
    (h := DerivedCategory.Q.map q)
  rw [hnat, Iso.inv_hom_id_app_assoc, ← DerivedCategory.Q.map_comp,
    ← DerivedCategory.Q.map_comp]

set_option backward.isDefEq.respectTransparency false in
/-- In degree `0`, the alternating extension `fromStrictMonoCechComplex` sends the restriction of a
global section along a cover to `cechAugmentation₀`. -/
private theorem fromStrictMonoCechComplex_zero_lift {X : TopCat.{u}} {ι : Type u} [LinearOrder ι]
    (U : ι → TopologicalSpace.Opens X)
    (G : (TopologicalSpace.Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) (s : G.obj (op ⊤)) :
    ((fromStrictMonoCechComplex (A := AddCommGrpCat.{u}) U).app G).f 0
      ((strictMonoCechComplexLift U G (W := G.obj (op ⊤))
        (fun _ => G.map (homOfLE le_top).op)) s) =
      cechAugmentation₀ U isTerminalTop G s := by
  have hmor : strictMonoCechComplexLift U G (W := G.obj (op ⊤))
      (fun _ => G.map (homOfLE le_top).op) ≫
      ((fromStrictMonoCechComplex (A := AddCommGrpCat.{u}) U).app G).f 0 =
      cechAugmentation₀ U isTerminalTop G := by
    rw [← cancel_mono (cechXIso U G 0).hom]
    apply Limits.Pi.hom_ext
    intro b
    have hb : Function.Injective b := fun x y _ => by
      apply Fin.ext; have hx := x.isLt; have hy := y.isLt; omega
    simp only [Category.assoc, cechXIso_hom_π]
    rw [fromStrictMonoCechComplex_app_f_π U G 0 hb, cechAugmentation₀_comp_π]
    have hinv : Finset.univ.inversions b = ∅ :=
      Finset.inversions_eq_empty_of_monotone (fun x y _ => by
        have hxy : x = y := by
          apply Fin.ext; have hx := x.isLt; have hy := y.isLt; omega
        rw [hxy]) Finset.univ
    rw [hinv, Finset.card_empty, pow_zero, one_smul, strictMonoCechComplexLift_π_assoc,
      ← G.map_comp]
    exact congrArg G.map (Subsingleton.elim _ _)
  exact ConcreteCategory.congr_hom hmor s

set_option backward.isDefEq.respectTransparency false in
/-- On a Leray cover, the degree `0` Leray isomorphism maps the Čech cohomology class of the
augmentation of a global section `s` to the `H⁰` class corresponding to `s` under `Sheaf.H.equiv₀`. -/
private theorem homologyCechComplexIsoH_zero_augmentation {X : TopCat.{u}} {ι : Type u}
    (U : ι → TopologicalSpace.Opens X) (hU : ⨆ i, U i = ⊤)
    (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (hG : ∀ s : Finset ι, s.Nonempty → ∀ k : ℕ, Subsingleton (G.H' (k + 1) (s.inf U)))
    (s : G.obj.obj (op ⊤))
    (c₀ : ((cechComplexFunctor U).obj G.obj).cycles 0)
    (hc₀ : ((cechComplexFunctor U).obj G.obj).iCycles 0 c₀ =
      cechAugmentation₀ U isTerminalTop G.obj s) :
    (TauCeti.Topology.homologyCechComplexIsoH U hU G hG 0).hom
      (((cechComplexFunctor U).obj G.obj).homologyπ 0 c₀) =
      (Sheaf.H.equiv₀ G isTerminalTop).symm s := by
  let C_full := cechComplexFunctor (A := AddCommGrpCat.{u}) U
  let K0 := (CochainComplex.single₀ AddCommGrpCat.{u}).obj (G.obj.obj (op ⊤))
  let eH := HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 (G.obj.obj (op ⊤))
  let eC := HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℕ) 0 (G.obj.obj (op ⊤))
  rw [TauCeti.Topology.homologyCechComplexIsoH_zero, TauCeti.Topology.homologyZeroCechIso_def]
  have haug := ConcreteCategory.congr_hom
    (TauCeti.CategoryTheory.homologyMap_cechAugmentation_comp_homologyZeroCechIso_hom
      U isTerminalTop ((Opens.coversTop_iff X U).2 hU) G)
    (eH.inv s)
  have hself : eH.inv = eC.inv ≫ K0.homologyπ 0 := by
    rw [← cancel_mono eH.hom, Iso.inv_hom_id, Category.assoc,
      HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom, Iso.inv_hom_id]
  have hcyc : HomologicalComplex.cyclesMap (cechAugmentation U isTerminalTop G.obj) 0 (eC.inv s) =
      c₀ := by
    apply (AddCommGrpCat.mono_iff_injective ((C_full.obj G.obj).iCycles 0)).1 inferInstance
    rw [hc₀]
    have hmor : eC.inv ≫ HomologicalComplex.cyclesMap (cechAugmentation U isTerminalTop G.obj) 0 ≫
        (C_full.obj G.obj).iCycles 0 = cechAugmentation₀ U isTerminalTop G.obj := by
      rw [HomologicalComplex.cyclesMap_i]
      dsimp only [eC]
      rw [HomologicalComplex.singleObjCyclesSelfIso, Iso.trans_inv, Category.assoc,
        HomologicalComplex.iCyclesIso_inv_hom_id_assoc]
      rw [← cancel_mono (cechXIso U G.obj 0).hom]
      apply Limits.Pi.hom_ext
      intro a
      simp only [Category.assoc, cechXIso_hom_π]
      rw [cechAugmentation_f_zero_comp_π, cechAugmentation₀_comp_π]
      have hsingle : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0
          (G.obj.obj (op ⊤))).inv = 𝟙 _ := by
        apply AddCommGrpCat.hom_ext
        ext x
        simp [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]
      rw [hsingle, Category.id_comp]
    simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom hmor s
  have hhom : HomologicalComplex.homologyMap (cechAugmentation U isTerminalTop G.obj) 0 (eH.inv s) =
      (C_full.obj G.obj).homologyπ 0 c₀ := by
    have hmor : eH.inv ≫ HomologicalComplex.homologyMap (cechAugmentation U isTerminalTop G.obj) 0 =
        eC.inv ≫ HomologicalComplex.cyclesMap (cechAugmentation U isTerminalTop G.obj) 0 ≫
          (C_full.obj G.obj).homologyπ 0 := by
      rw [hself, Category.assoc, HomologicalComplex.homologyπ_naturality]
    have hpt := ConcreteCategory.congr_hom hmor s
    simp only [ConcreteCategory.comp_apply] at hpt
    rw [hpt, hcyc]
  simp only [ConcreteCategory.comp_apply] at haug
  rw [hhom] at haug
  rw [haug]
  have hid : eH.hom (eH.inv s) = s := by
    rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
  rw [hid]
  rfl

/-- If an abelian sheaf complex `J` has injective terms, short exact cycle sequences between `-n`
and `0`, and bottom cycles isomorphic to a Leray sheaf `T`, then every intermediate cycle sheaf
`J.cycles (-p)` for `p ≤ n` is also Leray on the cover `U`. -/
private theorem cycles_leray_of_isIso_bottom {X : TopCat.{u}} {ι : Type u}
    (U : ι → TopologicalSpace.Opens X) (n : ℕ)
    (T : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (hT : ∀ s : Finset ι, s.Nonempty → ∀ k : ℕ, Subsingleton (T.H' (k + 1) (s.inf U)))
    (J : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ℤ)
    (hJ_inj : ∀ k : ℤ, Injective (J.X k))
    (b : T ⟶ J.cycles (-(n : ℤ))) [IsIso b]
    (hs : ∀ p : ℕ, p < n →
      (ShortComplex.mk (J.iCycles (-((p + 1 : ℕ) : ℤ)))
        (J.toCycles (-((p + 1 : ℕ) : ℤ)) (-(p : ℤ))) (J.iCycles_toCycles _ _)).ShortExact) :
    ∀ p : ℕ, p ≤ n → ∀ s : Finset ι, s.Nonempty → ∀ k : ℕ,
      Subsingleton ((J.cycles (-(p : ℤ))).H' (k + 1) (s.inf U)) := by
  have : ∀ k : ℤ, Injective (J.X k) := hJ_inj
  have haux : ∀ d : ℕ, d ≤ n → ∀ s : Finset ι, s.Nonempty → ∀ k : ℕ,
      Subsingleton ((J.cycles (-((n - d : ℕ) : ℤ))).H' (k + 1) (s.inf U)) := by
    intro d
    induction d with
    | zero =>
      intro _ s hsn k
      simp only [Nat.sub_zero]
      have : Subsingleton (T.H' (k + 1) (s.inf U)) := hT s hsn k
      let eH : T.H' (k + 1) (s.inf U) ≅ (J.cycles (-(n : ℤ))).H' (k + 1) (s.inf U) :=
        ((Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) (k + 1)).mapIso
          (asIso b)).app (op (s.inf U))
      refine subsingleton_of_forall_eq 0 fun x => ?_
      have hx : eH.inv x = 0 := Subsingleton.elim _ _
      have hcomp := congrArg eH.hom hx
      rw [map_zero] at hcomp
      have hid : eH.hom (eH.inv x) = x := by
        rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
      exact hid.symm.trans hcomp
    | succ d ih =>
      intro hd s hsn k
      have hlt : n - (d + 1) < n := by omega
      have hstep : n - (d + 1) + 1 = n - d := by omega
      have hX₁ : Subsingleton ((J.cycles (-((n - (d + 1) + 1 : ℕ) : ℤ))).H' (k + 2) (s.inf U)) := by
        rw [hstep]
        exact ih (by omega) s hsn (k + 1)
      have hX₂ : Subsingleton ((J.X (-((n - (d + 1) + 1 : ℕ) : ℤ))).H' (k + 1) (s.inf U)) :=
        subsingleton_sheafH_succ_of_injective _ k (s.inf U)
      exact CategoryTheory.Sheaf.H'.subsingleton_X₃ (hs (n - (d + 1)) hlt) (s.inf U) (k + 1)
        hX₂ hX₁
  intro p hp s hsn k
  have hpd : n - (n - p) = p := Nat.sub_sub_self hp
  simpa only [hpd] using haux (n - p) (Nat.sub_le n p) s hsn k

/-- Given a complex of abelian sheaves `J` with short exact cycle sequences and Leray cycles up to
degree `-n`, a signed ladder `g` starting at the `H⁰` class of a global section `s_Z0`, and a full
Čech staircase in `J` linking `s_Z0` to a Čech `n`-cocycle `z_full` of `T`, the terminal class
`g n` equals `Sheaf.H.map b n` applied to the Leray image of `z_full`. -/
private theorem sheafH_ladder_eq_of_cech_staircase {X : TopCat.{u}} {ι : Type u}
    (U : ι → TopologicalSpace.Opens X) (hU : ⨆ i, U i = ⊤) (n : ℕ)
    (T : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (hT : ∀ s : Finset ι, s.Nonempty → ∀ k : ℕ, Subsingleton (T.H' (k + 1) (s.inf U)))
    (J : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ℤ)
    (b : T ⟶ J.cycles (-(n : ℤ)))
    (hs : ∀ p : ℕ, p < n →
      (ShortComplex.mk (J.iCycles (-((p + 1 : ℕ) : ℤ)))
        (J.toCycles (-((p + 1 : ℕ) : ℤ)) (-(p : ℤ))) (J.iCycles_toCycles _ _)).ShortExact)
    (hLeray : ∀ p : ℕ, p ≤ n → ∀ s : Finset ι, s.Nonempty → ∀ k : ℕ,
      Subsingleton ((J.cycles (-(p : ℤ))).H' (k + 1) (s.inf U)))
    (g : ∀ p : ℕ, Sheaf.H (J.cycles (-(p : ℤ))) p)
    (hg : ∀ (p : ℕ) (hp : p < n), g (p + 1) =
      ((-1 : ℤ) ^ p) • Sheaf.H.δ (hs p hp) p (p + 1) rfl (g p))
    (s_Z0 : (J.cycles 0).obj.obj (op ⊤))
    (hg0 : g 0 = (Sheaf.H.equiv₀ (J.cycles 0) isTerminalTop).symm s_Z0)
    (z_full : ((cechComplexFunctor U).obj T.obj).X n)
    (z_cyc : ((cechComplexFunctor U).obj T.obj).cycles n)
    (hz_cyc : ((cechComplexFunctor U).obj T.obj).iCycles n z_cyc = z_full)
    (v : ∀ p : ℕ, ((cechComplexFunctor U).obj (J.X (-((p + 1 : ℕ) : ℤ))).obj).X p)
    (hvn : v n = 0)
    (hv0 : (((cechComplexFunctor U).map (J.iCycles 0).hom).f 0)
        (cechAugmentation₀ U isTerminalTop (J.cycles 0).obj s_Z0) =
      (((cechComplexFunctor U).map (J.d (-((0 + 1 : ℕ) : ℤ)) 0).hom).f 0) (v 0) +
        if hn : n = 0 then
          (eqToHom (by subst hn; rfl) :
            ((cechComplexFunctor U).obj (J.X (-(n : ℤ))).obj).X n ⟶
              ((cechComplexFunctor U).obj (J.X 0).obj).X 0)
            ((((cechComplexFunctor U).map (J.iCycles (-(n : ℤ))).hom).f n)
              ((((cechComplexFunctor U).map b.hom).f n) z_full))
        else 0)
    (hvsucc : ∀ (p : ℕ) (hp : p < n),
      ((cechComplexFunctor U).obj (J.X (-((p + 1 : ℕ) : ℤ))).obj).d p (p + 1) (v p) =
      (((cechComplexFunctor U).map (J.d (-((p + 1 + 1 : ℕ) : ℤ)) (-((p + 1 : ℕ) : ℤ))).hom).f
        (p + 1)) (v (p + 1)) +
        if hpn : p + 1 = n then
          ((-1 : ℤ) ^ (n * (n - 1) / 2)) •
            (eqToHom (by subst hpn; rfl) :
              ((cechComplexFunctor U).obj (J.X (-(n : ℤ))).obj).X n ⟶
                ((cechComplexFunctor U).obj (J.X (-((p + 1 : ℕ) : ℤ))).obj).X (p + 1))
              ((((cechComplexFunctor U).map (J.iCycles (-(n : ℤ))).hom).f n)
                ((((cechComplexFunctor U).map b.hom).f n) z_full))
        else 0) :
    g n = Sheaf.H.map b n
      ((TauCeti.Topology.homologyCechComplexIsoH U hU T hT n).hom
        (((cechComplexFunctor U).obj T.obj).homologyπ n z_cyc)) := by
  let : HasForget₂ AddCommGrpCat.{u} Ab.{u} := ⟨𝟭 _, rfl⟩
  have : (forget₂ AddCommGrpCat.{u} Ab.{u}).Additive := inferInstanceAs (𝟭 AddCommGrpCat.{u}).Additive
  have : (forget₂ AddCommGrpCat.{u} Ab.{u}).PreservesHomology :=
    inferInstanceAs (𝟭 AddCommGrpCat.{u}).PreservesHomology
  let C_full := cechComplexFunctor (A := AddCommGrpCat.{u}) U
  let r_Z0 : (C_full.obj (J.cycles 0).obj).X 0 :=
    cechAugmentation₀ U isTerminalTop (J.cycles 0).obj s_Z0
  have hr_Z0 : (C_full.obj (J.cycles 0).obj).d 0 1 r_Z0 = 0 := by
    simpa [r_Z0] using ConcreteCategory.congr_hom
      (cechAugmentation₀_comp_d U isTerminalTop (J.cycles 0).obj) s_Z0
  -- Degree `0` equation lifted along the monomorphism `iCycles 0`
  have hr0_eq :
      r_Z0 = if hn : n = 0 then
        (eqToHom (by subst hn; rfl) : (C_full.obj (J.cycles (-(n : ℤ))).obj).X n ⟶
          (C_full.obj (J.cycles 0).obj).X 0) (((C_full.map b.hom).f n) z_full)
      else
        ((C_full.map (J.toCycles (-((0 + 1 : ℕ) : ℤ)) 0).hom).f 0) (v 0) := by
    have hmono : Mono ((C_full.map (J.iCycles 0).hom).f 0) :=
      Functor.map_mono (sheafToPresheaf _ AddCommGrpCat.{u} ⋙ C_full ⋙
        HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.up ℕ) 0) (J.iCycles 0)
    apply (AddCommGrpCat.mono_iff_injective ((C_full.map (J.iCycles 0).hom).f 0)).1 hmono
    by_cases hn : n = 0
    · subst hn
      simp only [↓reduceDIte, eqToHom_refl, ConcreteCategory.id_apply]
      have h0 := hv0
      simp only [↓reduceDIte, hvn, map_zero, zero_add, eqToHom_refl,
        ConcreteCategory.id_apply] at h0
      exact h0
    · simp only [hn, ↓reduceDIte]
      have h0 := hv0
      simp only [hn, ↓reduceDIte, add_zero] at h0
      change ((C_full.map (J.iCycles 0).hom).f 0) r_Z0 = _
      rw [h0]
      have hd_fac : (J.d (-((0 + 1 : ℕ) : ℤ)) 0).hom =
          (J.toCycles (-((0 + 1 : ℕ) : ℤ)) 0).hom ≫ (J.iCycles 0).hom :=
        congrArg (fun φ => φ.hom) (HomologicalComplex.toCycles_i J (-((0 + 1 : ℕ) : ℤ)) 0).symm
      rw [hd_fac, CategoryTheory.Functor.map_comp, HomologicalComplex.comp_f,
        ConcreteCategory.comp_apply]
  -- Unified cycle cochains `α p` for `p ≤ n`
  let α : ∀ p : ℕ, p ≤ n → (C_full.obj (J.cycles (-(p : ℤ))).obj).X p := fun p _ =>
    if hpn : p = n then
      (eqToHom (by subst hpn; rfl) : (C_full.obj (J.cycles (-(n : ℤ))).obj).X n ⟶
        (C_full.obj (J.cycles (-(p : ℤ))).obj).X p)
        (((-1 : ℤ) ^ (n * (n - 1) / 2)) • (((C_full.map b.hom).f n) z_full))
    else
      ((C_full.map (J.toCycles (-((p + 1 : ℕ) : ℤ)) (-(p : ℤ))).hom).f p) (v p)
  have hα0 : α 0 (Nat.zero_le n) = r_Z0 := by
    rw [hr0_eq]
    by_cases hn : n = 0
    · subst hn
      simp [α]
    · have h0n : (0 : ℕ) ≠ n := Ne.symm hn
      dsimp only [α]
      simp only [hn, h0n, ↓reduceDIte]
      rfl
  -- Short exact sequences of Čech complexes `(S p).map C_full` for `p < n`
  have hSC : ∀ (p : ℕ) (hp : p < n),
      ((ShortComplex.mk (J.iCycles (-((p + 1 : ℕ) : ℤ)))
        (J.toCycles (-((p + 1 : ℕ) : ℤ)) (-(p : ℤ))) (J.iCycles_toCycles _ _)).map
        (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
          C_full)).ShortExact := by
    intro p hp
    exact TauCeti.CategoryTheory.shortExact_map_cechComplexFunctor U
      ((ShortComplex.mk (J.iCycles (-((p + 1 : ℕ) : ℤ)))
        (J.toCycles (-((p + 1 : ℕ) : ℤ)) (-(p : ℤ))) (J.iCycles_toCycles _ _)).map
        (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
      fun m a =>
        CategoryTheory.Sheaf.H'.shortExact_map_sheafSections (hs p hp) _
          (CompleteLattice.finite_product_of_forall_finset_inf
            (p := fun W => Subsingleton ((J.cycles (-((p + 1 : ℕ) : ℤ))).H' 1 W))
            U (fun s hsn => hLeray (p + 1) hp s hsn 0) a)
  -- Lift and coboundary equations for `v p` (completely free of `eqToHom`!)
  have hstep_lift : ∀ (p : ℕ) (hp : p < n),
      ((C_full.map (J.toCycles (-((p + 1 : ℕ) : ℤ)) (-(p : ℤ))).hom).f p) (v p) =
      α p (Nat.le_of_lt hp) := by
    intro p hp
    have hne : p ≠ n := Nat.ne_of_lt hp
    dsimp only [α]
    simp only [hne, ↓reduceDIte]
  have hstep_d : ∀ (p : ℕ) (hp : p < n),
      ((C_full.map (J.iCycles (-((p + 1 : ℕ) : ℤ))).hom).f (p + 1)) (α (p + 1) hp) =
      (C_full.obj (J.X (-((p + 1 : ℕ) : ℤ))).obj).d p (p + 1) (v p) := by
    intro p hp
    rw [hvsucc p hp]
    dsimp only [α]
    by_cases hpn : p + 1 = n
    · subst hpn
      simp only [↓reduceDIte, hvn, map_zero, zero_add, eqToHom_refl,
        ConcreteCategory.id_apply, map_zsmul]
      rfl
    · simp only [hpn, ↓reduceDIte, add_zero]
      have hd_fac : (J.d (-((p + 1 + 1 : ℕ) : ℤ)) (-((p + 1 : ℕ) : ℤ))).hom =
          (J.toCycles (-((p + 1 + 1 : ℕ) : ℤ)) (-((p + 1 : ℕ) : ℤ))).hom ≫
          (J.iCycles (-((p + 1 : ℕ) : ℤ))).hom :=
        congrArg (fun φ => φ.hom)
          (HomologicalComplex.toCycles_i J (-((p + 1 + 1 : ℕ) : ℤ)) (-((p + 1 : ℕ) : ℤ))).symm
      change ((C_full.map (J.iCycles (-((p + 1 : ℕ) : ℤ))).hom).f (p + 1))
          (((C_full.map (J.toCycles (-((p + 1 + 1 : ℕ) : ℤ)) (-((p + 1 : ℕ) : ℤ))).hom).f
            (p + 1)) (v (p + 1))) =
        ((C_full.map (J.d (-((p + 1 + 1 : ℕ) : ℤ)) (-((p + 1 : ℕ) : ℤ))).hom).f (p + 1))
          (v (p + 1))
      rw [hd_fac, CategoryTheory.Functor.map_comp, HomologicalComplex.comp_f,
        ConcreteCategory.comp_apply]
  -- Every `α p` is a Čech cocycle
  have hα_cyc : ∀ (p : ℕ) (hp : p ≤ n),
      (C_full.obj (J.cycles (-(p : ℤ))).obj).d p (p + 1) (α p hp) = 0 := by
    intro p hp
    cases p with
    | zero =>
      rw [hα0]
      exact hr_Z0
    | succ q =>
      exact (hSC q hp).d_eq_zero_of_f_eq_d_apply (i := q) (j := q + 1)
        (v q) (α (q + 1) hp) (hstep_d q hp) (q + 2)
  -- Induction on `p ≤ n`
  have hind : ∀ (p : ℕ) (hp : p ≤ n),
      g p = ((-1 : ℤ) ^ (p * (p - 1) / 2)) •
        (TauCeti.Topology.homologyCechComplexIsoH U hU (J.cycles (-(p : ℤ)))
          (hLeray p hp) p).hom
          (((C_full.obj (J.cycles (-(p : ℤ))).obj).homologyπ p)
            ((C_full.obj (J.cycles (-(p : ℤ))).obj).cyclesMk (α p hp) (p + 1) (by simp)
              (hα_cyc p hp))) := by
    intro p
    induction p with
    | zero =>
      intro hp
      simp only [Nat.zero_mul, Nat.zero_div, pow_zero, one_smul]
      rw [hg0]
      exact (homologyCechComplexIsoH_zero_augmentation U hU (J.cycles 0) (hLeray 0 hp) s_Z0
        ((C_full.obj (J.cycles 0).obj).cyclesMk (α 0 hp) 1 (by simp) (hα_cyc 0 hp))
        ((HomologicalComplex.i_cyclesMk (C_full.obj (J.cycles 0).obj) (α 0 hp) 1 (by simp)
          (hα_cyc 0 hp)).trans hα0)).symm
    | succ p ih =>
      intro hp
      have hlt : p < n := hp
      rw [hg p hlt, ih (Nat.le_of_lt hlt), map_zsmul, smul_smul]
      have hpow : ((-1 : ℤ) ^ p) * ((-1 : ℤ) ^ (p * (p - 1) / 2)) =
          ((-1 : ℤ) ^ ((p + 1) * p / 2)) := by
        rw [← pow_add]
        congr 1
        have h2 : 2 * (p + p * (p - 1) / 2) = 2 * ((p + 1) * p / 2) := by
          have heven1 : 2 ∣ p * (p - 1) := by
            cases p with
            | zero => simp
            | succ m =>
              simpa [Nat.mul_comm] using (Nat.even_mul_succ_self m).two_dvd
          have heven2 : 2 ∣ (p + 1) * p := by
            simpa [Nat.mul_comm] using (Nat.even_mul_succ_self p).two_dvd
          rw [Nat.mul_add, Nat.mul_div_cancel' heven1, Nat.mul_div_cancel' heven2]
          cases p with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel]
            ring
        omega
      simp only [Nat.add_sub_cancel]
      rw [hpow]
      congr 1
      have hdelta := ConcreteCategory.congr_hom
        (HodgeAtoms.delta_comp_homologyCechComplexIsoH hU
          (ShortComplex.mk (J.iCycles (-((p + 1 : ℕ) : ℤ)))
            (J.toCycles (-((p + 1 : ℕ) : ℤ)) (-(p : ℤ))) (J.iCycles_toCycles _ _))
          (hs p hlt) (hSC p hlt) (hLeray (p + 1) hp) (hLeray p (Nat.le_of_lt hlt)) p)
        (((C_full.obj (J.cycles (-(p : ℤ))).obj).homologyπ p)
          ((C_full.obj (J.cycles (-(p : ℤ))).obj).cyclesMk (α p (Nat.le_of_lt hlt)) (p + 1)
            (by simp) (hα_cyc p (Nat.le_of_lt hlt))))
      simp only [ConcreteCategory.comp_apply, AddCommGrpCat.hom_ofHom] at hdelta
      rw [← hdelta]
      congr 1
      exact (hSC p hlt).δ_apply p (p + 1) rfl
        (α p (Nat.le_of_lt hlt)) (hα_cyc p (Nat.le_of_lt hlt))
        (v p) (hstep_lift p hlt)
        (α (p + 1) hp) (hstep_d p hlt) (p + 2) (by simp)
  -- Specialize at `p = n` and cancel `(-1)^binom(n,2) * (-1)^binom(n,2) = 1`
  rw [hind n le_rfl]
  have hαn : α n le_rfl =
      ((-1 : ℤ) ^ (n * (n - 1) / 2)) • (((C_full.map b.hom).f n) z_full) := by
    simp [α]
  have hcyc_n :
      ((C_full.obj (J.cycles (-(n : ℤ))).obj).homologyπ n)
        ((C_full.obj (J.cycles (-(n : ℤ))).obj).cyclesMk (α n le_rfl) (n + 1) (by simp)
          (hα_cyc n le_rfl)) =
      ((-1 : ℤ) ^ (n * (n - 1) / 2)) •
        HomologicalComplex.homologyMap (C_full.map b.hom) n
          (((C_full.obj T.obj).homologyπ n) z_cyc) := by
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.homologyπ_naturality,
      ConcreteCategory.comp_apply, ← map_zsmul]
    congr 1
    apply (AddCommGrpCat.mono_iff_injective ((C_full.obj (J.cycles (-(n : ℤ))).obj).iCycles n)).1
      inferInstance
    change (ConcreteCategory.hom
      ((forget₂ AddCommGrpCat.{u} Ab.{u}).map
        ((C_full.obj (J.cycles (-(n : ℤ))).obj).iCycles n)))
      ((C_full.obj (J.cycles (-(n : ℤ))).obj).cyclesMk (α n le_rfl) (n + 1) (by simp)
        (hα_cyc n le_rfl)) = _
    rw [HomologicalComplex.i_cyclesMk (C_full.obj (J.cycles (-(n : ℤ))).obj) (α n le_rfl) (n + 1)
        (by simp) (hα_cyc n le_rfl),
      map_zsmul, ← ConcreteCategory.comp_apply,
      HomologicalComplex.cyclesMap_i, ConcreteCategory.comp_apply, hz_cyc, hαn]
  rw [hcyc_n, map_zsmul, smul_smul]
  have hsign_sq : ((-1 : ℤ) ^ (n * (n - 1) / 2)) * ((-1 : ℤ) ^ (n * (n - 1) / 2)) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hsign_sq, one_smul]
  have hnat_b := ConcreteCategory.congr_hom
    (TauCeti.Topology.homologyMap_comp_homologyCechComplexIsoH_hom U hU hT (hLeray n le_rfl) b n)
    (((C_full.obj T.obj).homologyπ n) z_cyc)
  simp only [ConcreteCategory.comp_apply, AddCommGrpCat.hom_ofHom] at hnat_b
  exact hnat_b

/-- Pushing an ordered staircase `strictCechStaircase U e γ z` along a chain map `q : F(I) ⟶ J`
into an abelian sheaf complex `J` with short exact Leray cycle sequences identifies the terminal
class `g n` of the signed ladder with `Sheaf.H.map b n c`. -/
private theorem push_strictCechStaircase_to_ladder {P : Scheme.{u}} (T : P.Modules)
    [T.IsQuasicoherent] (n : ℕ)
    {ι : Type u} [LinearOrder ι] [Finite ι] (U : ι → P.Opens)
    (hAffine : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤)
    (z : AddCommGrpCat.of (ULift.{u} ℤ) ⟶
      ((strictMonoCechComplexFunctor U).obj ((SheafOfModules.toSheaf P.ringCatSheaf).obj T).obj).X n)
    (hz : z ≫ ((strictMonoCechComplexFunctor U).obj
      ((SheafOfModules.toSheaf P.ringCatSheaf).obj T).obj).d n (n + 1) = 0)
    (I : CochainComplex P.Modules ℤ) (e : (K[P, -(n : ℤ)]).obj T ⟶ I)
    (γ : (K[P, 0]).obj O[P] ⟶ I)
    (hw : strictCechStaircase U e γ z)
    (J : CochainComplex (Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}) ℤ)
    (q : ((SheafOfModules.toSheaf P.ringCatSheaf).mapHomologicalComplex (ComplexShape.up ℤ)).obj I ⟶ J)
    (b : (SheafOfModules.toSheaf P.ringCatSheaf).obj T ⟶ J.cycles (-(n : ℤ)))
    (hb_eq : (SheafOfModules.toSheaf P.ringCatSheaf).map
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(n : ℤ)) T).inv ≫
          e.f (-(n : ℤ))) ≫ q.f (-(n : ℤ)) = b ≫ J.iCycles (-(n : ℤ)))
    (u_Z0 : (SheafOfModules.toSheaf P.ringCatSheaf).obj O[P] ⟶ J.cycles 0)
    (hu_eq : (SheafOfModules.toSheaf P.ringCatSheaf).map
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 O[P]).inv ≫ γ.f 0) ≫ q.f 0 =
        u_Z0 ≫ J.iCycles 0)
    (hs : ∀ p : ℕ, p < n →
      (ShortComplex.mk (J.iCycles (-((p + 1 : ℕ) : ℤ)))
        (J.toCycles (-((p + 1 : ℕ) : ℤ)) (-(p : ℤ))) (J.iCycles_toCycles _ _)).ShortExact)
    (hLeray : ∀ p : ℕ, p ≤ n → ∀ s : Finset ι, s.Nonempty → ∀ k : ℕ,
      Subsingleton ((J.cycles (-(p : ℤ))).H' (k + 1) (s.inf U)))
    (g : ∀ p : ℕ, Sheaf.H (J.cycles (-(p : ℤ))) p)
    (hg : ∀ (p : ℕ) (hp : p < n), g (p + 1) =
      ((-1 : ℤ) ^ p) • Sheaf.H.δ (hs p hp) p (p + 1) rfl (g p))
    (hg0 : g 0 = (Sheaf.H.equiv₀ (J.cycles 0) isTerminalTop).symm
      (u_Z0.hom.app (op ⊤) (1 : P.presheaf.obj (op ⊤)))) :
    let A := ((SheafOfModules.toSheaf P.ringCatSheaf).obj T).obj
    let C := (strictMonoCechComplexFunctor U).obj A
    g n = Sheaf.H.map b n
      ((AlgebraicGeometry.Scheme.Modules.homologyCechComplexIsoCohomology U hAffine hcover T n).hom
        (HomologicalComplex.homologyMap (strictMonoCechComplexHomotopyEquiv U A).inv n
          ((C.liftCycles' z (n + 1) (by simp) hz ≫ C.homologyπ n) (ULift.up (1 : ℤ))))) := by
  intro A C
  let F := SheafOfModules.toSheaf P.ringCatSheaf
  let unitSection : (F.obj O[P]).obj.obj (op ⊤) := (1 : P.presheaf.obj (op ⊤))
  let s_Z0 : (J.cycles 0).obj.obj (op ⊤) := u_Z0.hom.app (op ⊤) unitSection
  have hT_leray : ∀ s : Finset ι, s.Nonempty → ∀ k : ℕ,
      Subsingleton ((F.obj T).H' (k + 1) (s.inf U)) :=
    fun s hsn k =>
      AlgebraicGeometry.Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen T
        (hAffine s hsn) k
  obtain ⟨w, hwn, hw0, hwsucc⟩ := (strictCechStaircase_iff U e γ z).mp hw
  let C_ord := strictMonoCechComplexFunctor (A := AddCommGrpCat.{u}) U
  let C_full := cechComplexFunctor (A := AddCommGrpCat.{u}) U
  let toFull := fromStrictMonoCechComplex (A := AddCommGrpCat.{u}) U
  let qf : ∀ k : ℤ, F.obj (I.X k) ⟶ J.X k := fun k => q.f k
  -- Reindex `w p` to degree `-((p + 1 : ℕ) : ℤ)` and push to `C_full(J)`
  let w' : ∀ p : ℕ, (C_ord.obj (F.obj (I.X (-((p + 1 : ℕ) : ℤ)))).obj).X p := fun p =>
    (eqToHom (congrArg (fun k => (C_ord.obj (F.obj (I.X k)).obj).X p)
      (show -(p : ℤ) - 1 = -((p + 1 : ℕ) : ℤ) by omega))) (w p)
  have hw'n : w' n = 0 := by
    dsimp only [w']
    rw [hwn, map_zero]
  let v : ∀ p : ℕ, (C_full.obj (J.X (-((p + 1 : ℕ) : ℤ))).obj).X p := fun p =>
    (toFull.app (J.X (-((p + 1 : ℕ) : ℤ))).obj).f p
      ((C_ord.map (qf (-((p + 1 : ℕ) : ℤ))).hom).f p (w' p))
  have hvn : v n = 0 := by
    dsimp only [v]
    rw [hw'n, map_zero, map_zero]
  let z_full : (C_full.obj A).X n :=
    (toFull.app A).f n (z (ULift.up (1 : ℤ)))
  let z_cyc : (C_full.obj A).cycles n :=
    (HomologicalComplex.cyclesMap (strictMonoCechComplexHomotopyEquiv U A).inv n)
      ((C.liftCycles' z (n + 1) (by simp) hz) (ULift.up (1 : ℤ)))
  have hz_cyc : (C_full.obj A).iCycles n z_cyc = z_full := by
    have hmor : C.liftCycles' z (n + 1) (by simp) hz ≫
        HomologicalComplex.cyclesMap (strictMonoCechComplexHomotopyEquiv U A).inv n ≫
        (C_full.obj A).iCycles n = z ≫ (toFull.app A).f n := by
      rw [HomologicalComplex.cyclesMap_i, HomologicalComplex.liftCycles_i_assoc,
        strictMonoCechComplexHomotopyEquiv_inv]
    simpa only [z_cyc, z_full, ConcreteCategory.comp_apply] using
      ConcreteCategory.congr_hom hmor (ULift.up (1 : ℤ))
  have hc_eq : (TauCeti.Topology.homologyCechComplexIsoH U hcover (F.obj T) hT_leray n).hom
      (((C_full.obj A).homologyπ n) z_cyc) =
      (AlgebraicGeometry.Scheme.Modules.homologyCechComplexIsoCohomology U hAffine hcover T n).hom
        (HomologicalComplex.homologyMap (strictMonoCechComplexHomotopyEquiv U A).inv n
          ((C.liftCycles' z (n + 1) (by simp) hz ≫ C.homologyπ n) (ULift.up (1 : ℤ)))) := by
    dsimp only [z_cyc]
    rw [AlgebraicGeometry.Scheme.Modules.homologyCechComplexIsoCohomology_def U hAffine hcover T
      hT_leray n]
    congr 1
    rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyπ_naturality,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  -- Push `r_I`, `z'_I`, and vertical differentials `I.d` from `C_ord(I')` to `C_full(J)`
  have hpush_r :
      (toFull.app (J.X 0).obj).f 0 ((C_ord.map (qf 0).hom).f 0
        ((strictMonoCechComplexLift U (F.obj (I.X 0)).obj (W := (F.obj (I.X 0)).obj.obj (op ⊤))
          (fun _ => (F.obj (I.X 0)).obj.map (homOfLE le_top).op))
          ((F.map ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 O[P]).inv ≫
            γ.f 0)).hom.app (op ⊤) unitSection))) =
      ((C_full.map (J.iCycles 0).hom).f 0)
        (cechAugmentation₀ U isTerminalTop (J.cycles 0).obj s_Z0) := by
    have hnat : (toFull.app (J.X 0).obj).f 0 ((C_ord.map (qf 0).hom).f 0
        ((strictMonoCechComplexLift U (F.obj (I.X 0)).obj (W := (F.obj (I.X 0)).obj.obj (op ⊤))
          (fun _ => (F.obj (I.X 0)).obj.map (homOfLE le_top).op))
          ((F.map ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 O[P]).inv ≫
            γ.f 0)).hom.app (op ⊤) unitSection))) =
        ((C_full.map (qf 0).hom).f 0) ((toFull.app (F.obj (I.X 0)).obj).f 0
          ((strictMonoCechComplexLift U (F.obj (I.X 0)).obj (W := (F.obj (I.X 0)).obj.obj (op ⊤))
            (fun _ => (F.obj (I.X 0)).obj.map (homOfLE le_top).op))
            ((F.map ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 O[P]).inv ≫
              γ.f 0)).hom.app (op ⊤) unitSection))) := by
      have hn := ConcreteCategory.congr_hom
        (congrArg (fun f => f.f 0) (toFull.naturality (qf 0).hom))
        ((strictMonoCechComplexLift U (F.obj (I.X 0)).obj (W := (F.obj (I.X 0)).obj.obj (op ⊤))
          (fun _ => (F.obj (I.X 0)).obj.map (homOfLE le_top).op))
          ((F.map ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 O[P]).inv ≫
            γ.f 0)).hom.app (op ⊤) unitSection))
      simpa only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] using hn
    rw [hnat, fromStrictMonoCechComplex_zero_lift, ← ConcreteCategory.comp_apply,
      TauCeti.CategoryTheory.augmentation₀_naturality, ConcreteCategory.comp_apply]
    have hu_pt : (qf 0).hom.app (op ⊤)
        ((F.map ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 O[P]).inv ≫
          γ.f 0)).hom.app (op ⊤) unitSection) =
        (J.iCycles 0).hom.app (op ⊤) s_Z0 := by
      simpa [s_Z0, qf] using ConcreteCategory.congr_hom
        (congrArg (fun φ => φ.hom.app (op ⊤)) hu_eq) unitSection
    rw [hu_pt, ← ConcreteCategory.comp_apply,
      ← TauCeti.CategoryTheory.augmentation₀_naturality, ConcreteCategory.comp_apply]
  have hpush_z :
      (toFull.app (J.X (-(n : ℤ))).obj).f n ((C_ord.map (qf (-(n : ℤ))).hom).f n
        ((C_ord.map (F.map
          ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(n : ℤ)) T).inv ≫
            e.f (-(n : ℤ)))).hom).f n (z (ULift.up (1 : ℤ))))) =
      ((C_full.map (J.iCycles (-(n : ℤ))).hom).f n)
        (((C_full.map b.hom).f n) z_full) := by
    have hcomp_ord : (C_ord.map (qf (-(n : ℤ))).hom).f n
        ((C_ord.map (F.map
          ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(n : ℤ)) T).inv ≫
            e.f (-(n : ℤ)))).hom).f n (z (ULift.up (1 : ℤ)))) =
        (C_ord.map (b ≫ J.iCycles (-(n : ℤ))).hom).f n (z (ULift.up (1 : ℤ))) := by
      rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f,
        ← CategoryTheory.Functor.map_comp]
      have hhom : (F.map ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ)
          (-(n : ℤ)) T).inv ≫ e.f (-(n : ℤ)))).hom ≫ (qf (-(n : ℤ))).hom =
          (b ≫ J.iCycles (-(n : ℤ))).hom :=
        congrArg (fun φ => φ.hom) hb_eq
      rw [hhom]
    rw [hcomp_ord]
    have hnat : (toFull.app (J.X (-(n : ℤ))).obj).f n
        ((C_ord.map (b ≫ J.iCycles (-(n : ℤ))).hom).f n (z (ULift.up (1 : ℤ)))) =
        ((C_full.map (b ≫ J.iCycles (-(n : ℤ))).hom).f n) z_full := by
      have hn := ConcreteCategory.congr_hom
        (congrArg (fun f => f.f n) (toFull.naturality (b ≫ J.iCycles (-(n : ℤ))).hom))
        (z (ULift.up (1 : ℤ)))
      simpa only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply, z_full] using hn
    rw [hnat]
    have hhom2 : (b ≫ J.iCycles (-(n : ℤ))).hom = b.hom ≫ (J.iCycles (-(n : ℤ))).hom := rfl
    rw [hhom2, CategoryTheory.Functor.map_comp, HomologicalComplex.comp_f,
      ConcreteCategory.comp_apply]
  have hpush_d : ∀ (k₁ k₂ : ℤ) (p : ℕ) (x : (C_ord.obj (F.obj (I.X k₁)).obj).X p),
      (toFull.app (J.X k₂).obj).f p ((C_ord.map (qf k₂).hom).f p
        ((C_ord.map (F.map (I.d k₁ k₂)).hom).f p x)) =
      (C_full.map (J.d k₁ k₂).hom).f p
        ((toFull.app (J.X k₁).obj).f p ((C_ord.map (qf k₁).hom).f p x)) := by
    intro k₁ k₂ p x
    have hcomm : (F.map (I.d k₁ k₂)).hom ≫ (qf k₂).hom =
        (qf k₁).hom ≫ (J.d k₁ k₂).hom := by
      have hq : q.f k₁ ≫ J.d k₁ k₂ =
          (SheafOfModules.toSheaf P.ringCatSheaf).map (I.d k₁ k₂) ≫ q.f k₂ := by
        set_option backward.isDefEq.respectTransparency false in
        simpa only [Functor.mapHomologicalComplex_obj_d] using q.comm k₁ k₂
      exact congrArg (fun φ => φ.hom) hq.symm
    have h1 : (C_ord.map (qf k₂).hom).f p ((C_ord.map (F.map (I.d k₁ k₂)).hom).f p x) =
        (C_ord.map (J.d k₁ k₂).hom).f p ((C_ord.map (qf k₁).hom).f p x) := by
      rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f,
        ← CategoryTheory.Functor.map_comp, hcomm, CategoryTheory.Functor.map_comp,
        HomologicalComplex.comp_f, ConcreteCategory.comp_apply]
    rw [h1]
    have hn := ConcreteCategory.congr_hom
      (congrArg (fun f => f.f p) (toFull.naturality (J.d k₁ k₂).hom))
      ((C_ord.map (qf k₁).hom).f p x)
    simpa only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] using hn
  -- Helper transporting `I.d k₁ k₂` along `k₁ = k₁'`
  have hd_transport : ∀ {k₁ k₁' k₂ : ℤ} (hk : k₁ = k₁') (p : ℕ)
      (x : (C_ord.obj (F.obj (I.X k₁)).obj).X p),
      ((C_ord.map (F.map (I.d k₁ k₂)).hom).f p) x =
      ((C_ord.map (F.map (I.d k₁' k₂)).hom).f p)
        ((eqToHom (congrArg (fun k => (C_ord.obj (F.obj (I.X k)).obj).X p) hk)) x) := by
    intro k₁ k₁' k₂ hk p x
    subst hk
    simp
  have hv0 : (((C_full.map (J.iCycles 0).hom).f 0)
      (cechAugmentation₀ U isTerminalTop (J.cycles 0).obj s_Z0)) =
    (((C_full.map (J.d (-((0 + 1 : ℕ) : ℤ)) 0).hom).f 0) (v 0)) +
      if hn : n = 0 then
        (eqToHom (by subst hn; rfl) :
          (C_full.obj (J.X (-(n : ℤ))).obj).X n ⟶ (C_full.obj (J.X 0).obj).X 0)
          (((C_full.map (J.iCycles (-(n : ℤ))).hom).f n)
            (((C_full.map b.hom).f n) z_full))
      else 0 := by
    have h0_push := congrArg
      (fun x => (toFull.app (J.X 0).obj).f 0 ((C_ord.map (qf 0).hom).f 0 x)) hw0
    simp only [map_add] at h0_push
    rw [hpush_r] at h0_push
    rw [hd_transport (show (-((0 : ℕ) : ℤ) - 1) = -((0 + 1 : ℕ) : ℤ) by omega) 0 (w 0)] at h0_push
    rw [hpush_d (-((0 + 1 : ℕ) : ℤ)) 0 0 (w' 0)] at h0_push
    rw [h0_push]
    congr 1
    by_cases hn : n = 0
    · subst hn
      simpa using hpush_z
    · simp [hn]
  have hvsucc : ∀ (p : ℕ) (hp : p < n),
    (C_full.obj (J.X (-((p + 1 : ℕ) : ℤ))).obj).d p (p + 1) (v p) =
    (((C_full.map (J.d (-((p + 1 + 1 : ℕ) : ℤ)) (-((p + 1 : ℕ) : ℤ))).hom).f (p + 1))
      (v (p + 1))) +
      if hpn : p + 1 = n then
        ((-1 : ℤ) ^ (n * (n - 1) / 2)) •
          (eqToHom (by subst hpn; rfl) :
            (C_full.obj (J.X (-(n : ℤ))).obj).X n ⟶
              (C_full.obj (J.X (-((p + 1 : ℕ) : ℤ))).obj).X (p + 1))
            (((C_full.map (J.iCycles (-(n : ℤ))).hom).f n)
              (((C_full.map b.hom).f n) z_full))
      else 0 := by
    intro p hp
    have hpush_succ := congrArg
      (fun x => (toFull.app (J.X (-((p + 1 : ℕ) : ℤ))).obj).f (p + 1)
        ((C_ord.map (qf (-((p + 1 : ℕ) : ℤ))).hom).f (p + 1) x))
      (hwsucc p hp)
    have hlhs :
        (toFull.app (J.X (-((p + 1 : ℕ) : ℤ))).obj).f (p + 1)
          ((C_ord.map (qf (-((p + 1 : ℕ) : ℤ))).hom).f (p + 1)
            ((C_ord.obj (F.obj (I.X (-((p + 1 : ℕ) : ℤ)))).obj).d p (p + 1) (w' p))) =
        (C_full.obj (J.X (-((p + 1 : ℕ) : ℤ))).obj).d p (p + 1) (v p) := by
      have hcomm1 := ConcreteCategory.congr_hom
        ((C_ord.map (qf (-((p + 1 : ℕ) : ℤ))).hom).comm p (p + 1)) (w' p)
      have hcomm2 := ConcreteCategory.congr_hom
        ((toFull.app (J.X (-((p + 1 : ℕ) : ℤ))).obj).comm p (p + 1))
        ((C_ord.map (qf (-((p + 1 : ℕ) : ℤ))).hom).f p (w' p))
      simp only [ConcreteCategory.comp_apply] at hcomm1 hcomm2
      rw [← hcomm1, ← hcomm2]
    change (toFull.app (J.X (-((p + 1 : ℕ) : ℤ))).obj).f (p + 1)
        ((C_ord.map (qf (-((p + 1 : ℕ) : ℤ))).hom).f (p + 1)
          ((C_ord.obj (F.obj (I.X (-((p + 1 : ℕ) : ℤ)))).obj).d p (p + 1) (w' p))) = _
      at hpush_succ
    rw [hlhs] at hpush_succ
    rw [hpush_succ]
    simp only [map_add]
    rw [hd_transport
      (show (-((p + 1 : ℕ) : ℤ) - 1) = -((p + 1 + 1 : ℕ) : ℤ) by omega) (p + 1) (w (p + 1))]
    rw [hpush_d (-((p + 1 + 1 : ℕ) : ℤ)) (-((p + 1 : ℕ) : ℤ)) (p + 1) (w' (p + 1))]
    congr 1
    by_cases hpn : p + 1 = n
    · subst hpn
      simp only [↓reduceDIte, map_zsmul, eqToHom_refl, ConcreteCategory.id_apply]
      rw [hpush_z]
    · simp [hpn]
  rw [← hc_eq]
  exact sheafH_ladder_eq_of_cech_staircase U hcover n (F.obj T) hT_leray J b hs hLeray g hg
    s_Z0 hg0 z_full z_cyc hz_cyc v hvn hv0 hvsucc

/-- For an exact functor `F : C₁ ⥤ C₂` into an abelian category with enough injectives and a
complex `I` quasi-isomorphic to `T[n]` via `e` with a morphism `γ : OP[0] ⟶ I`, there is a shifted
injective resolution `J` of `F(T)`, a quasi-isomorphism `q : F(I) ⟶ J` inducing a derived
isomorphism `a`, cycle inclusions `i p`, an isomorphism `b : F(T) ⟶ J.cycles (-n)`, a cycle map
`u_Z0 : F(OP) ⟶ J.cycles 0`, and short exact cycle sequences for `p < n`, compatible with `e` and
`γ` both in components and in the derived category. -/
private theorem exists_injective_cycle_resolution
    {C₁ C₂ : Type*} [Category C₁] [Abelian C₁]
    [Category C₂] [Abelian C₂] [EnoughInjectives C₂]
    (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (n : ℕ) (T OP : C₁)
    (I : CochainComplex C₁ ℤ)
    (e : (CochainComplex.singleFunctor C₁ (-(n : ℤ))).obj T ⟶ I)
    (he : QuasiIso e)
    (γ : (CochainComplex.singleFunctor C₁ 0).obj OP ⟶ I) :
    ∃ (J : CochainComplex C₂ ℤ)
      (q : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I ⟶ J)
      (a : F.mapDerivedCategory.obj (DerivedCategory.Q.obj I) ≅ DerivedCategory.Q.obj J)
      (i : ∀ p : ℕ, (CochainComplex.singleFunctor C₂ (-(p : ℤ))).obj
        (J.cycles (-(p : ℤ))) ⟶ J)
      (b : F.obj T ⟶ J.cycles (-(n : ℤ)))
      (u_Z0 : F.obj OP ⟶ J.cycles 0),
      (∀ p : ℕ, p < n →
        (ShortComplex.mk (J.iCycles (-((p + 1 : ℕ) : ℤ)))
          (J.toCycles (-((p + 1 : ℕ) : ℤ)) (-(p : ℤ))) (J.iCycles_toCycles _ _)).ShortExact) ∧
      (∀ k : ℤ, Injective (J.X k)) ∧
      IsIso b ∧
      (∀ p : ℕ, (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ)
        (-(p : ℤ)) (J.cycles (-(p : ℤ)))).inv ≫ (i p).f (-(p : ℤ)) = J.iCycles (-(p : ℤ))) ∧
      (F.map ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(n : ℤ)) T).inv ≫
        e.f (-(n : ℤ))) ≫ q.f (-(n : ℤ)) = b ≫ J.iCycles (-(n : ℤ))) ∧
      (F.map ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 OP).inv ≫
        γ.f 0) ≫ q.f 0 = u_Z0 ≫ J.iCycles 0) ∧
      ((DerivedCategory.singleFunctor C₂ 0).map u_Z0 ≫ DerivedCategory.Q.map (i 0) =
        (F.mapDerivedCategorySingleFunctor 0).inv.app OP ≫
          F.mapDerivedCategory.map (DerivedCategory.Q.map γ) ≫ a.hom) ∧
      ((DerivedCategory.singleFunctor C₂ (-(n : ℤ))).map b ≫ DerivedCategory.Q.map (i n) =
        (F.mapDerivedCategorySingleFunctor (-(n : ℤ))).inv.app T ≫
          F.mapDerivedCategory.map (DerivedCategory.Q.map e) ≫ a.hom) := by
  let R : InjectiveResolution (F.obj T) := injectiveResolution (F.obj T)
  let J : CochainComplex C₂ ℤ := R.cochainComplex⟦(n : ℤ)⟧
  have hJ_inj : ∀ k : ℤ, Injective (J.X k) := by
    intro k
    dsimp only [J]
    rw [CochainComplex.shiftFunctor_obj_X']
    infer_instance
  have : J.IsStrictlyGE (-(n : ℤ)) :=
    (J.isStrictlyGE_iff (-(n : ℤ))).mpr fun k hk => by
      change IsZero (R.cochainComplex.X (k + (n : ℤ)))
      exact CochainComplex.isZero_of_isStrictlyGE R.cochainComplex 0 (k + (n : ℤ)) (by omega)
  have : J.IsKInjective := inferInstance
  -- Quasi-isomorphism from `(F.obj T)[n]` into `J`
  let ι_J : (CochainComplex.singleFunctor C₂ (-(n : ℤ))).obj (F.obj T) ⟶ J :=
    ((CochainComplex.singleFunctors C₂).shiftIso (n : ℤ) (-(n : ℤ)) 0
      (add_neg_cancel _)).inv.app (F.obj T) ≫
      (shiftFunctor (CochainComplex C₂ ℤ) (n : ℤ)).map R.ι'
  have hι_J : QuasiIso ι_J := by
    have hshift_qiso : QuasiIso ((shiftFunctor (CochainComplex C₂ ℤ) (n : ℤ)).map R.ι') :=
      inferInstance
    have h1 : QuasiIso (((CochainComplex.singleFunctors C₂).shiftIso (n : ℤ) (-(n : ℤ)) 0
        (add_neg_cancel _)).inv.app (F.obj T)) := by
      have : IsIso (((CochainComplex.singleFunctors C₂).shiftIso (n : ℤ) (-(n : ℤ)) 0
          (add_neg_cancel _)).inv.app (F.obj T)) :=
        (((CochainComplex.singleFunctors C₂).shiftIso (n : ℤ) (-(n : ℤ)) 0
          (add_neg_cancel _)).app (F.obj T)).isIso_inv
      exact quasiIso_of_isIso _
    exact quasiIso_comp _ _ (hφ := h1) (hφ' := hshift_qiso)
  -- Apply `F` to `I`, `e`, `γ`
  let I' : CochainComplex C₂ ℤ := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  let e' : (CochainComplex.singleFunctor C₂ (-(n : ℤ))).obj (F.obj T) ⟶ I' :=
    (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) (-(n : ℤ))).inv.app T ≫
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map e
  have hFe_qiso : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map e) := by
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
    have : IsIso (DerivedCategory.Q.map e) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := e)).mpr he
    have : IsIso (F.mapDerivedCategory.map (DerivedCategory.Q.map e)) :=
      Functor.map_isIso F.mapDerivedCategory (DerivedCategory.Q.map e)
    have : IsIso (F.mapDerivedCategoryFactors.hom.app I) :=
      (F.mapDerivedCategoryFactors.app I).isIso_hom
    have : IsIso (F.mapDerivedCategoryFactors.hom.app
        ((CochainComplex.singleFunctor C₁ (-(n : ℤ))).obj T)) :=
      (F.mapDerivedCategoryFactors.app
        ((CochainComplex.singleFunctor C₁ (-(n : ℤ))).obj T)).isIso_hom
    have hnat := F.mapDerivedCategoryFactors_hom_naturality e
    have : IsIso (F.mapDerivedCategoryFactors.hom.app
          ((CochainComplex.singleFunctor C₁ (-(n : ℤ))).obj T) ≫
        DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map e)) := by
      rw [← hnat]
      exact IsIso.comp_isIso
    exact IsIso.of_isIso_comp_left
      (F.mapDerivedCategoryFactors.hom.app
        ((CochainComplex.singleFunctor C₁ (-(n : ℤ))).obj T))
      (DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map e))
  have he'_qiso : QuasiIso e' := by
    have : IsIso ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ)
        (-(n : ℤ))).inv.app T) :=
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ)
        (-(n : ℤ))).app T).isIso_inv
    have h1 : QuasiIso ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ)
        (-(n : ℤ))).inv.app T) := quasiIso_of_isIso _
    exact quasiIso_comp _ _ (hφ := h1) (hφ' := hFe_qiso)
  -- Represent `Q(e')⁻¹ ≫ Q(ι_J)` by a chain map `q : I' ⟶ J`
  have : QuasiIso e' := he'_qiso
  have : QuasiIso ι_J := hι_J
  let ψ : DerivedCategory.Q.obj I' ⟶ DerivedCategory.Q.obj J :=
    (asIso (DerivedCategory.Q.map e')).inv ≫ DerivedCategory.Q.map ι_J
  have : IsIso ψ := by
    have h1 : IsIso (asIso (DerivedCategory.Q.map e')).inv :=
      Iso.isIso_inv (asIso (DerivedCategory.Q.map e'))
    have h2 : IsIso (DerivedCategory.Q.map ι_J) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := ι_J)).mpr hι_J
    exact IsIso.comp_isIso
  obtain ⟨q, hq⟩ : ∃ q : I' ⟶ J, DerivedCategory.Q.map q = ψ :=
    Stacks.DerivedCategory.Q_map_surjective_of_isKInjective I' J ψ
  have hq_iso : IsIso (DerivedCategory.Q.map q) := by
    rw [hq]; infer_instance
  have : IsIso (DerivedCategory.Q.map q) := hq_iso
  have hq_qiso : QuasiIso q := (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := q)).mp hq_iso
  have : QuasiIso q := hq_qiso
  let a : F.mapDerivedCategory.obj (DerivedCategory.Q.obj I) ≅ DerivedCategory.Q.obj J :=
    F.mapDerivedCategoryFactors.app I ≪≫ asIso (DerivedCategory.Q.map q)
  -- Chain inclusions of cycles `i p`
  let i : ∀ p : ℕ, (CochainComplex.singleFunctor C₂ (-(p : ℤ))).obj (J.cycles (-(p : ℤ))) ⟶ J :=
    fun p => HomologicalComplex.mkHomFromSingle (J.iCycles (-(p : ℤ)))
      (fun k _ => J.iCycles_d _ _)
  have hi : ∀ p : ℕ, (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ)
      (-(p : ℤ)) (J.cycles (-(p : ℤ)))).inv ≫ (i p).f (-(p : ℤ)) = J.iCycles (-(p : ℤ)) := by
    intro p
    simp [i, HomologicalComplex.mkHomFromSingle, HomologicalComplex.singleObjXSelf]
  -- Lift `(e' ≫ q)` at degree `-n` to cycles `b : F.obj T ⟶ J.cycles (-n)`
  have heq_d : ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(n : ℤ)) (F.obj T)).inv ≫
      (e' ≫ q).f (-(n : ℤ))) ≫ J.d (-(n : ℤ)) (-(n : ℤ) + 1) = 0 := by
    rw [Category.assoc, (e' ≫ q).comm (-(n : ℤ)) (-(n : ℤ) + 1),
      HomologicalComplex.single_obj_d, zero_comp, comp_zero]
  let b : F.obj T ⟶ J.cycles (-(n : ℤ)) :=
    J.liftCycles ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(n : ℤ)) (F.obj T)).inv ≫
      (e' ≫ q).f (-(n : ℤ))) (-(n : ℤ) + 1) (by simp) heq_d
  have hb_i : b ≫ J.iCycles (-(n : ℤ)) =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(n : ℤ)) (F.obj T)).inv ≫
      (e' ≫ q).f (-(n : ℤ)) :=
    J.liftCycles_i _ _ _ _
  have hb_chain : (CochainComplex.singleFunctor C₂ (-(n : ℤ))).map b ≫ i n = e' ≫ q := by
    apply HomologicalComplex.from_single_hom_ext
    rw [HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self, Category.assoc]
    have hi' : (i n).f (-(n : ℤ)) =
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(n : ℤ))
          (J.cycles (-(n : ℤ)))).hom ≫ J.iCycles (-(n : ℤ)) := by
      rw [← hi n, Iso.hom_inv_id_assoc]
    rw [hi', Category.assoc, Iso.inv_hom_id_assoc, hb_i, Iso.hom_inv_id_assoc]
  -- `b` is an isomorphism since `e' ≫ q` is a quasi-isomorphism and `J` is strictly `≥ -n`
  have hb_iso : IsIso b := by
    have hqeq : QuasiIso (e' ≫ q) := quasiIso_comp _ _
    have hqeq_at : QuasiIsoAt (e' ≫ q) (-(n : ℤ)) := (quasiIso_iff (e' ≫ q)).mp hqeq (-(n : ℤ))
    have : IsIso (HomologicalComplex.homologyMap (e' ≫ q) (-(n : ℤ))) :=
      (quasiIsoAt_iff_isIso_homologyMap (e' ≫ q) (-(n : ℤ))).mp hqeq_at
    have hJd_zero : J.d (-(n : ℤ) - 1) (-(n : ℤ)) = 0 :=
      (CochainComplex.isZero_of_isStrictlyGE J (-(n : ℤ)) (-(n : ℤ) - 1) (by omega)).eq_of_src _ _
    have : IsIso (J.homologyπ (-(n : ℤ))) :=
      J.isIso_homologyπ (-(n : ℤ) - 1) (-(n : ℤ)) (by simp) hJd_zero
    have hcyc : (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) (-(n : ℤ))
        (F.obj T)).inv ≫ HomologicalComplex.cyclesMap (e' ≫ q) (-(n : ℤ)) = b := by
      rw [← cancel_mono (J.iCycles (-(n : ℤ))), Category.assoc, HomologicalComplex.cyclesMap_i,
        hb_i, HomologicalComplex.singleObjCyclesSelfIso, Iso.trans_inv, Category.assoc,
        HomologicalComplex.iCyclesIso_inv_hom_id_assoc]
    have hhom : b ≫ J.homologyπ (-(n : ℤ)) =
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) (-(n : ℤ))
          (F.obj T)).inv ≫ HomologicalComplex.homologyMap (e' ≫ q) (-(n : ℤ)) := by
      rw [← hcyc, Category.assoc, ← HomologicalComplex.homologyπ_naturality]
      have hself : (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) (-(n : ℤ))
          (F.obj T)).inv =
          (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) (-(n : ℤ))
            (F.obj T)).inv ≫
          ((CochainComplex.singleFunctor C₂ (-(n : ℤ))).obj (F.obj T)).homologyπ (-(n : ℤ)) := by
        rw [← cancel_mono (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ)
            (-(n : ℤ)) (F.obj T)).hom, Iso.inv_hom_id, Category.assoc,
          HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom, Iso.inv_hom_id]
      rw [hself]
      simp only [Category.assoc]
    have : IsIso (b ≫ J.homologyπ (-(n : ℤ))) := by
      rw [hhom]; infer_instance
    exact IsIso.of_isIso_comp_right b (J.homologyπ (-(n : ℤ)))
  -- Exactness of `J` away from `-n` and short exact cycle sequences `hs`
  have hJ_exact : ∀ j : ℤ, j ≠ -(n : ℤ) → J.ExactAt j := by
    intro j hj
    have : QuasiIsoAt ι_J j := (quasiIso_iff ι_J).mp hι_J j
    rw [← exactAt_iff_of_quasiIsoAt ι_J j]
    exact HomologicalComplex.ExactAt.of_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (-(n : ℤ)) (F.obj T) j hj)
  let hs : ∀ p : ℕ, p < n →
      (ShortComplex.mk (J.iCycles (-((p + 1 : ℕ) : ℤ)))
        (J.toCycles (-((p + 1 : ℕ) : ℤ)) (-(p : ℤ))) (J.iCycles_toCycles _ _)).ShortExact :=
    fun p hp => J.shortExact_mk_iCycles_toCycles (-((p + 1 : ℕ) : ℤ)) (-(p : ℤ))
      (by change -((p + 1 : ℕ) : ℤ) + 1 = -(p : ℤ); omega)
      (hJ_exact (-(p : ℤ)) (by omega))
  -- Lift `γ' ≫ q` in degree `0` to `u_Z0 : F.obj OP ⟶ J.cycles 0`
  let γ' : (CochainComplex.singleFunctor C₂ 0).obj (F.obj OP) ⟶ I' :=
    (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app OP ≫
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map γ
  have hγq_d : ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj OP)).inv ≫
      (γ' ≫ q).f 0) ≫ J.d 0 1 = 0 := by
    rw [Category.assoc, (γ' ≫ q).comm 0 1,
      HomologicalComplex.single_obj_d, zero_comp, comp_zero]
  let u_Z0 : F.obj OP ⟶ J.cycles 0 :=
    J.liftCycles ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj OP)).inv ≫
      (γ' ≫ q).f 0) 1 (by simp) hγq_d
  have hu_Z0_i : u_Z0 ≫ J.iCycles 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj OP)).inv ≫ (γ' ≫ q).f 0 :=
    J.liftCycles_i _ _ _ _
  have hu_Z0_chain : (CochainComplex.singleFunctor C₂ 0).map u_Z0 ≫ i 0 = γ' ≫ q := by
    apply HomologicalComplex.from_single_hom_ext
    rw [HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self, Category.assoc]
    have hi0' : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (J.cycles 0)).inv ≫
        (i 0).f 0 = J.iCycles 0 := hi 0
    have hi0 : (i 0).f 0 =
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (J.cycles 0)).hom ≫
          J.iCycles 0 := by
      rw [← hi0', Iso.hom_inv_id_assoc]
    rw [hi0, Category.assoc, Iso.inv_hom_id_assoc, hu_Z0_i, Iso.hom_inv_id_assoc]
  -- Component equalities `hb_eq`, `hu_eq`
  have hb_eq : F.map ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(n : ℤ))
      T).inv ≫ e.f (-(n : ℤ))) ≫ q.f (-(n : ℤ)) = b ≫ J.iCycles (-(n : ℤ)) := by
    rw [hb_i]
    dsimp only [e']
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      Functor.mapHomologicalComplex_map_f, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, F.map_comp, Category.assoc]
  have hu_eq : F.map ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 OP).inv ≫
      γ.f 0) ≫ q.f 0 = u_Z0 ≫ J.iCycles 0 := by
    rw [hu_Z0_i]
    dsimp only [γ']
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      Functor.mapHomologicalComplex_map_f, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, F.map_comp, Category.assoc]
  -- Derived endpoint equalities `hu_Q` and `he'_eq`
  have hQ_map_single : ∀ (k : ℤ) (M : C₁)
      (f : (CochainComplex.singleFunctor C₁ k).obj M ⟶ I),
      (F.mapDerivedCategorySingleFunctor k).inv.app M ≫
        F.mapDerivedCategory.map (DerivedCategory.Q.map f) ≫ a.hom =
      DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex F
        (ComplexShape.up ℤ) k).inv.app M ≫
        (F.mapHomologicalComplex (ComplexShape.up ℤ)).map f ≫ q) := by
    intro k M f
    have ha : a.hom = F.mapDerivedCategoryFactors.hom.app I ≫
        DerivedCategory.Q.map q := by
      dsimp only [a]
      rw [Iso.trans_hom, asIso_hom, Iso.app_hom]
    rw [ha]
    exact singleFunctor_inv_app_comp F I J q k M f
  have he'_eq : (DerivedCategory.singleFunctor C₂ (-(n : ℤ))).map b ≫
      DerivedCategory.Q.map (i n) =
      (F.mapDerivedCategorySingleFunctor (-(n : ℤ))).inv.app T ≫
        F.mapDerivedCategory.map (DerivedCategory.Q.map e) ≫ a.hom := by
    rw [hQ_map_single (-(n : ℤ)) T e]
    have hmap := congrArg DerivedCategory.Q.map hb_chain
    rw [DerivedCategory.Q.map_comp] at hmap
    dsimp only [e'] at hmap
    rw [Category.assoc] at hmap
    have hQ := DerivedCategory.Q_map_single_map C₂ (-(n : ℤ)) b
    exact (congrArg (fun x => x ≫ DerivedCategory.Q.map (i n)) hQ.symm).trans hmap
  have hu_Q : (DerivedCategory.singleFunctor C₂ 0).map u_Z0 ≫
      DerivedCategory.Q.map (i 0) =
      (F.mapDerivedCategorySingleFunctor 0).inv.app OP ≫
        F.mapDerivedCategory.map (DerivedCategory.Q.map γ) ≫ a.hom := by
    rw [hQ_map_single 0 OP γ]
    have hmap := congrArg DerivedCategory.Q.map hu_Z0_chain
    rw [DerivedCategory.Q.map_comp] at hmap
    dsimp only [γ'] at hmap
    rw [Category.assoc] at hmap
    have hQ := DerivedCategory.Q_map_single_map C₂ 0 u_Z0
    exact (congrArg (fun x => x ≫ DerivedCategory.Q.map (i 0)) hQ.symm).trans hmap
  exact ⟨J, q, a, i, b, u_Z0, hs, hJ_inj, hb_iso, hi, hb_eq, hu_eq, hu_Q, he'_eq⟩

/-- An ordered staircase admits an abelian sheaf resolution with a ladder of cohomology classes of its cycles. The initial class includes as the represented global section evaluated at the constant unit, the steps are connecting maps with sign (−1)^p, and the last class is induced by the ordered Leray class via the coefficient map to the bottom cycles. The endpoint inclusions agree with the original chain maps after forgetting scalars. -/
theorem strictCechStaircase_cycles {P : Scheme.{u}} (T : P.Modules) [T.IsQuasicoherent] (n : ℕ)
    {ι : Type u} [LinearOrder ι] [Finite ι] (U : ι → P.Opens)
    (hAffine : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤)
    (z : AddCommGrpCat.of (ULift.{u} ℤ) ⟶
      ((strictMonoCechComplexFunctor U).obj ((SheafOfModules.toSheaf P.ringCatSheaf).obj T).obj).X n)
    (hz : z ≫ ((strictMonoCechComplexFunctor U).obj
      ((SheafOfModules.toSheaf P.ringCatSheaf).obj T).obj).d n (n + 1) = 0)
    (I : CochainComplex P.Modules ℤ) (e : (K[P, -(n : ℤ)]).obj T ⟶ I)
    (he : QuasiIso e) (γ : (K[P, 0]).obj O[P] ⟶ I)
    (hw : strictCechStaircase U e γ z) :
    let A := ((SheafOfModules.toSheaf P.ringCatSheaf).obj T).obj
    let C := (strictMonoCechComplexFunctor U).obj A
    let c := 
      ((AlgebraicGeometry.Scheme.Modules.homologyCechComplexIsoCohomology U hAffine hcover T n).hom
        (HomologicalComplex.homologyMap (strictMonoCechComplexHomotopyEquiv U A).inv n
          ((C.liftCycles' z (n + 1) (by simp) hz ≫ C.homologyπ n) (ULift.up (1 : ℤ)))))
    let F := SheafOfModules.toSheaf P.ringCatSheaf
    let OP := SheafOfModules.unit P.ringCatSheaf
    let unitSection : (F.obj OP).obj.obj (op ⊤) := by
      change (P.presheaf.obj (op ⊤) : Type u)
      exact 1
    let constantUnit := Abelian.Ext.homEquiv₀
      ((Sheaf.H.equiv₀ (F.obj OP) isTerminalTop).symm unitSection)
    ∃ (J : CochainComplex ((Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u})) ℤ)
      (a : F.mapDerivedCategory.obj (DerivedCategory.Q.obj I) ≅ DerivedCategory.Q.obj J)
      (i : ∀ p : ℕ, (CochainComplex.singleFunctor ((Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u})) (-(p : ℤ))).obj
      (J.cycles (-(p : ℤ))) ⟶ J)
      (b : F.obj T ⟶ J.cycles (-(n : ℤ)))
      (g : ∀ p : ℕ, Sheaf.H (J.cycles (-(p : ℤ))) p)
      (hs : ∀ p : ℕ, p < n →
      (ShortComplex.mk (J.iCycles (-((p+1 : ℕ) : ℤ))) (J.toCycles (-((p+1 : ℕ) : ℤ)) (-(p : ℤ))) (J.iCycles_toCycles _ _)).ShortExact),
      (∀ p : ℕ, (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ)
        (-(p : ℤ)) (J.cycles (-(p : ℤ)))).inv ≫ (i p).f (-(p : ℤ)) = J.iCycles (-(p : ℤ))) ∧
      (∀ (p : ℕ) (hp : p < n), g (p+1) =
        ((-1 : ℤ)^p) • Sheaf.H.δ (hs p hp) p (p+1) rfl (g p)) ∧
      g n = Sheaf.H.map b n c ∧
      (DerivedCategory.singleFunctor ((Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u})) 0).map (Abelian.Ext.homEquiv₀ (g 0)) ≫
        DerivedCategory.Q.map (i 0) =
        (DerivedCategory.singleFunctor _ 0).map constantUnit ≫
          (F.mapDerivedCategorySingleFunctor 0).inv.app OP ≫
          F.mapDerivedCategory.map (DerivedCategory.Q.map γ) ≫ a.hom ∧
      (DerivedCategory.singleFunctor ((Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u})) (-(n : ℤ))).map b ≫ DerivedCategory.Q.map (i n) =
        (F.mapDerivedCategorySingleFunctor (-(n : ℤ))).inv.app T ≫
          F.mapDerivedCategory.map (DerivedCategory.Q.map e) ≫ a.hom := by
  classical
  intro A C c F OP unitSection constantUnit
  obtain ⟨J, q, a, i, b, u_Z0, hs, hJ_inj, hb_iso, hi, hb_eq, hu_eq, hu_Q, he'_eq⟩ :=
    exists_injective_cycle_resolution F n T OP I e he γ
  have hT_leray : ∀ s : Finset ι, s.Nonempty → ∀ k : ℕ,
      Subsingleton ((F.obj T).H' (k + 1) (s.inf U)) :=
    fun s hsn k =>
      AlgebraicGeometry.Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen T
        (hAffine s hsn) k
  have hLeray := cycles_leray_of_isIso_bottom U n (F.obj T) hT_leray J hJ_inj b hs
  -- Define `g` by the signed connecting-map recurrence up to `n` and `0` above
  let s_Z0 : (J.cycles 0).obj.obj (op ⊤) := u_Z0.hom.app (op ⊤) unitSection
  let g : ∀ p : ℕ, Sheaf.H (J.cycles (-(p : ℤ))) p :=
    Nat.rec ((Sheaf.H.equiv₀ (J.cycles 0) isTerminalTop).symm s_Z0)
      (fun p gp => if hp : p < n then
        ((-1 : ℤ) ^ p) • Sheaf.H.δ (hs p hp) p (p + 1) rfl gp else 0)
  have hg : ∀ (p : ℕ) (hp : p < n), g (p + 1) =
      ((-1 : ℤ) ^ p) • Sheaf.H.δ (hs p hp) p (p + 1) rfl (g p) := by
    intro p hp
    dsimp only [g]
    simp only [hp, ↓reduceDIte]
  have h0_eq : (DerivedCategory.singleFunctor
      (Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}) 0).map
      (Abelian.Ext.homEquiv₀ (g 0)) ≫ DerivedCategory.Q.map (i 0) =
      (DerivedCategory.singleFunctor _ 0).map constantUnit ≫
        (F.mapDerivedCategorySingleFunctor 0).inv.app OP ≫
        F.mapDerivedCategory.map (DerivedCategory.Q.map γ) ≫ a.hom := by
    have hhom0 : Abelian.Ext.homEquiv₀ (g 0) = constantUnit ≫ u_Z0 := by
      apply Abelian.Ext.homEquiv₀.symm.injective
      rw [Equiv.symm_apply_apply, Abelian.Ext.homEquiv₀_symm_apply]
      rw [show g 0 = Sheaf.H.map u_Z0 0
          ((Sheaf.H.equiv₀ (F.obj OP) isTerminalTop).symm unitSection) from
        (Sheaf.H.equiv₀_symm_naturality isTerminalTop u_Z0 unitSection).symm]
      have hx : (Sheaf.H.equiv₀ (F.obj OP) isTerminalTop).symm unitSection =
          Abelian.Ext.mk₀ constantUnit := by
        dsimp only [constantUnit]
        exact (Abelian.Ext.mk₀_homEquiv₀_apply _).symm
      rw [hx, Sheaf.H.map_apply, Abelian.Ext.mk₀_comp_mk₀]
    rw [hhom0, CategoryTheory.Functor.map_comp, Category.assoc, hu_Q]
  have hn_eq : g n = Sheaf.H.map b n c :=
    push_strictCechStaircase_to_ladder T n U hAffine hcover z hz I e γ hw J q b hb_eq u_Z0
      hu_eq hs hLeray g hg rfl
  exact ⟨J, a, i, b, g, hs, hi, hg, hn_eq, h0_eq, he'_eq⟩

end HodgeAtoms
