module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrowChild1
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrowChild4
import all HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrowChild1
import all HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrowChild3
import all HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrowChild4
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrow.chart_ratio_partial
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrow.proj_euler_derivation
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.kahler_differentials_public.relativePresheafDerivationAsSchemeDerivation
import all HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.kahler_differentials_public.relativePresheafDerivationAsSchemeDerivation
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.chart_frames.cotangent_local_frame
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.chart_frames.twist_local_frame
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.twist_multiplication_iso.mu11_isomorphism.standard_open_cover
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import all TauCeti.AlgebraicGeometry.LineBundle.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.Limits
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

namespace HodgeAtoms

private def sigmaProj {X : Scheme.{0}} (M : X.Modules) (k : Fin 6) :
    (∐ fun (_ : Fin 6) => M) ⟶ M :=
  Sigma.desc fun l => if l = k then 𝟙 M else 0

private lemma sigmaι_comp_sigmaProj {X : Scheme.{0}} (M : X.Modules) (l k : Fin 6) :
    Sigma.ι (fun (_ : Fin 6) => M) l ≫ sigmaProj M k = if l = k then 𝟙 M else 0 :=
  Sigma.ι_comp_desc _ l

private lemma sum_sigmaProj_comp_sigmaι {X : Scheme.{0}} (M : X.Modules) :
    ∑ k : Fin 6, sigmaProj M k ≫ Sigma.ι (fun (_ : Fin 6) => M) k =
      𝟙 (∐ fun (_ : Fin 6) => M) := by
  apply Sigma.hom_ext
  intro l
  rw [Preadditive.comp_sum, Category.comp_id]
  have hterm : ∀ k : Fin 6,
      Sigma.ι (fun (_ : Fin 6) => M) l ≫ sigmaProj M k ≫ Sigma.ι (fun (_ : Fin 6) => M) k =
        if k = l then Sigma.ι (fun (_ : Fin 6) => M) l else 0 := by
    intro k
    rw [← Category.assoc, sigmaι_comp_sigmaProj]
    by_cases h : k = l
    · subst h; simp
    · have h' : l ≠ k := fun hc => h hc.symm
      simp [h, h']
  simp [hterm]

private def restrictSigmaIso {X : Scheme.{0}} (U : X.Opens) (M : X.Modules) :
    (∐ fun (_ : Fin 6) => (Scheme.Modules.overEquiv U).functor.obj (M.over U)) ≅
      (Scheme.Modules.restrictFunctor U.ι).obj (∐ fun (_ : Fin 6) => M) := by
  let W := Scheme.Modules.restrictFunctor U.ι
  let TLoc : (U : Scheme).Modules := (Scheme.Modules.overEquiv U).functor.obj (M.over U)
  let hom : (∐ fun (_ : Fin 6) => TLoc) ⟶ W.obj (∐ fun (_ : Fin 6) => M) :=
    Sigma.desc fun k =>
      ((Scheme.Modules.overFunctorEquiv U).app M).hom ≫
        W.map (Sigma.ι (fun (_ : Fin 6) => M) k)
  let inv : W.obj (∐ fun (_ : Fin 6) => M) ⟶ (∐ fun (_ : Fin 6) => TLoc) :=
    ∑ k : Fin 6, W.map (sigmaProj M k) ≫ ((Scheme.Modules.overFunctorEquiv U).app M).inv ≫
      Sigma.ι (fun (_ : Fin 6) => TLoc) k
  refine ⟨hom, inv, ?_, ?_⟩
  · apply Sigma.hom_ext
    intro l
    dsimp only [hom, inv]
    rw [← Category.assoc, Sigma.ι_comp_desc, Category.comp_id, Preadditive.comp_sum]
    have hterm : ∀ k : Fin 6,
        (((Scheme.Modules.overFunctorEquiv U).app M).hom ≫
            W.map (Sigma.ι (fun _ : Fin 6 => M) l)) ≫
          W.map (sigmaProj M k) ≫ ((Scheme.Modules.overFunctorEquiv U).app M).inv ≫
            Sigma.ι (fun _ : Fin 6 => TLoc) k =
        if k = l then Sigma.ι (fun _ : Fin 6 => TLoc) l else 0 := by
      intro k
      rw [Category.assoc, ← Category.assoc (W.map (Sigma.ι _ l)), ← W.map_comp, sigmaι_comp_sigmaProj]
      by_cases h : k = l
      · subst h
        simp only [↓reduceIte, W.map_id, Category.id_comp, ← Category.assoc, Iso.hom_inv_id]
      · have h' : l ≠ k := fun hc => h hc.symm
        simp [h, h']
    simp [hterm]; rfl
  · dsimp only [inv, hom]
    rw [Preadditive.sum_comp]
    calc ∑ k : Fin 6, (W.map (sigmaProj M k) ≫ ((Scheme.Modules.overFunctorEquiv U).app M).inv ≫
            Sigma.ι (fun _ : Fin 6 => TLoc) k) ≫
            Sigma.desc (fun k => ((Scheme.Modules.overFunctorEquiv U).app M).hom ≫
              W.map (Sigma.ι (fun _ : Fin 6 => M) k))
        = ∑ k : Fin 6, W.map (sigmaProj M k ≫ Sigma.ι (fun _ : Fin 6 => M) k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Category.assoc, Category.assoc, Sigma.ι_comp_desc,
              ← Category.assoc ((Scheme.Modules.overFunctorEquiv U).app M).inv,
              Iso.inv_hom_id, Category.id_comp, ← W.map_comp]
      _ = W.map (∑ k : Fin 6, sigmaProj M k ≫ Sigma.ι (fun _ : Fin 6 => M) k) :=
            (W.map_sum _ _).symm
      _ = 𝟙 _ := by rw [sum_sigmaProj_comp_sigmaι, W.map_id]

private lemma restrictSigmaIso_ι {X : Scheme.{0}} (U : X.Opens) (M : X.Modules) (k : Fin 6) :
    Sigma.ι (fun (_ : Fin 6) => (Scheme.Modules.overEquiv U).functor.obj (M.over U)) k ≫
        (restrictSigmaIso U M).hom =
      ((Scheme.Modules.overFunctorEquiv U).app M).hom ≫
        (Scheme.Modules.restrictFunctor U.ι).map (Sigma.ι (fun (_ : Fin 6) => M) k) := by
  dsimp only [restrictSigmaIso]
  exact Sigma.ι_comp_desc (fun l : Fin 6 =>
    ((Scheme.Modules.overFunctorEquiv U).app M).hom ≫
      (Scheme.Modules.restrictFunctor U.ι).map (Sigma.ι (fun (_ : Fin 6) => M) l)) k

private lemma restrict_sum_comp_inv {X : Scheme.{0}} (U : X.Opens) (Ω M : X.Modules)
    (ρk : Fin 6 → (Ω ⟶ M))
    (iCot : (∐ fun (_ : Fin 6) => (Scheme.Modules.overEquiv U).functor.obj (M.over U)) ≅
      (Scheme.Modules.restrictFunctor U.ι).obj (∐ fun (_ : Fin 6) => M))
    (hiCot : ∀ k : Fin 6,
      Sigma.ι (fun (_ : Fin 6) => (Scheme.Modules.overEquiv U).functor.obj (M.over U)) k ≫ iCot.hom =
        ((Scheme.Modules.overFunctorEquiv U).app M).hom ≫
          (Scheme.Modules.restrictFunctor U.ι).map (Sigma.ι (fun (_ : Fin 6) => M) k)) :
    (Scheme.Modules.restrictFunctor U.ι).map (∑ k : Fin 6, ρk k ≫ Sigma.ι (fun (_ : Fin 6) => M) k) ≫
        iCot.inv =
      ∑ k : Fin 6, (Scheme.Modules.restrictFunctor U.ι).map (ρk k) ≫
        ((Scheme.Modules.overFunctorEquiv U).app M).inv ≫
          Sigma.ι (fun (_ : Fin 6) => (Scheme.Modules.overEquiv U).functor.obj (M.over U)) k := by
  let W := Scheme.Modules.restrictFunctor U.ι
  apply (cancel_mono iCot.hom).mp
  rw [Category.assoc, iCot.inv_hom_id, Category.comp_id, W.map_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [W.map_comp, Category.assoc, Category.assoc, hiCot k,
    ← Category.assoc ((Scheme.Modules.overFunctorEquiv U).app M).inv,
    Iso.inv_hom_id, Category.id_comp]

private lemma eq_inv_comp_of_hom_comp_eq {Y : Scheme.{0}} {M₁ M₂ M₃ : Y.Modules}
    (e : M₁ ≅ M₂) {f : M₂ ⟶ M₃} {g : M₁ ⟶ M₃} (h : e.hom ≫ f = g) : f = e.inv ≫ g := by
  rw [← h, ← Category.assoc, e.inv_hom_id, Category.id_comp]

private lemma overEquiv_map_zero {X : Scheme.{0}} (U : X.Opens)
    {M N : SheafOfModules (X.ringCatSheaf.over U)} :
    (Scheme.Modules.overEquiv U).functor.map (0 : M ⟶ N) = 0 := rfl

private lemma overEquiv_map_sub {X : Scheme.{0}} (U : X.Opens)
    {M N : SheafOfModules (X.ringCatSheaf.over U)} (f g : M ⟶ N) :
    (Scheme.Modules.overEquiv U).functor.map (f - g) =
      (Scheme.Modules.overEquiv U).functor.map f -
        (Scheme.Modules.overEquiv U).functor.map g := rfl

private lemma sum_two_terms_eq {Y : Scheme.{0}} {M₁ M : Y.Modules}
    (i j : Fin 6) (a : Fin 6 → (M₁ ⟶ M)) (x y : M₁ ⟶ M)
    (h : ∀ k : Fin 6, a k = (if k = i then x else 0) - (if k = j then y else 0)) :
    ∑ k : Fin 6, a k ≫ Sigma.ι (fun _ : Fin 6 => M) k =
      x ≫ Sigma.ι (fun _ : Fin 6 => M) i - y ≫ Sigma.ι (fun _ : Fin 6 => M) j := by
  have hsplit : ∀ k : Fin 6,
      a k ≫ Sigma.ι (fun _ : Fin 6 => M) k =
        (if k = i then x ≫ Sigma.ι (fun _ : Fin 6 => M) i else 0) -
          (if k = j then y ≫ Sigma.ι (fun _ : Fin 6 => M) j else 0) := by
    intro k
    rw [h k, Preadditive.sub_comp]
    congr 1
    · split_ifs with hk
      · subst hk; rfl
      · exact Limits.zero_comp
    · split_ifs with hk
      · subst hk; rfl
      · exact Limits.zero_comp
  simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma unitHom_eq_of_top_eq {Y : Scheme.{0}} {M : Y.Modules}
    (α β : (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ⟶ M)
    (htop : (α.val.app (op ⊤)) (1 : Γ(Y, ⊤)) = (β.val.app (op ⊤)) (1 : Γ(Y, ⊤))) :
    α = β := by
  apply M.unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  intro V
  let iV : V.unop ⟶ (⊤ : Y.Opens) := homOfLE le_top
  have h1 := (M.unitHomEquiv α).property iV.op
  have h2 := (M.unitHomEquiv β).property iV.op
  rw [← h1, ← h2]
  exact congrArg (M.val.map iV.op) htop

private lemma presheaf_map_eqToHom_mp {X : Scheme.{0}} (M : X.Modules) {V₁ V₂ : X.Opens}
    (h : V₁ = V₂) (s : Γ(M, V₂)) :
    M.presheaf.map (eqToHom h.symm).op
      (Eq.mp (congrArg (fun V : X.Opens => (Γ(M, V) : Type)) h.symm) s) = s := by
  subst h; simp

private lemma eval_over_restrictAppTopIso {X : Scheme.{0}} (U : X.Opens) (M : X.Modules)
    (hUnit : (SheafOfModules.unit (U : Scheme).ringCatSheaf : (U : Scheme).Modules) =
      (Scheme.Modules.overEquiv U).functor.obj (SheafOfModules.unit (X.ringCatSheaf.over U)))
    (α : SheafOfModules.unit (X.ringCatSheaf.over U) ⟶ M.over U) :
    (M.restrictAppTopIso U).hom
      ((((eqToHom hUnit ≫ (Scheme.Modules.overEquiv U).functor.map α) ≫
          ((Scheme.Modules.overFunctorEquiv U).app M).hom).val.app (op ⊤))
        (1 : Γ((U : Scheme), ⊤))) =
    (α.val.app (op (Over.mk (𝟙 U)))) (1 : Γ(X, U)) := by
  rw [Scheme.Modules.restrictAppTopIso_hom]
  let topOver : Over U := (TopologicalSpace.Opens.overEquivalence U).symm.functor.obj ⊤
  let fOver : Over.mk (𝟙 U) ⟶ topOver :=
    Over.homMk (eqToHom U.ι_image_top.symm) (Subsingleton.elim _ _)
  have hnat := (ConcreteCategory.congr_hom (α.val.naturality fOver.op) (1 : Γ(X, U.ι ''ᵁ ⊤))).symm
  change M.presheaf.map (eqToHom U.ι_image_top.symm).op
      ((α.val.app (op topOver)) (1 : Γ(X, U.ι ''ᵁ ⊤))) =
    (α.val.app (op (Over.mk (𝟙 U)))) (X.presheaf.map (eqToHom U.ι_image_top.symm).op 1) at hnat
  rw [map_one] at hnat
  exact hnat

private lemma trivializationGenerator_eq_ιFree {X : Scheme.{0}} (M : X.Modules) (U : X.Opens)
    (e : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ M.over U) :
    Scheme.Modules.trivializationGenerator M e =
      ((SheafOfModules.ιFree PUnit.unit ≫ e.hom).val.app (op (Over.mk (𝟙 U)))) (1 : Γ(X, U)) := by
  change ((TauCeti.SheafOfModules.freePUnitIsoUnit _).inv ≫ e.hom).val.app
    (op (Over.mk (𝟙 U))) (1 : Γ(X, U)) = _
  rw [TauCeti.SheafOfModules.freePUnitIsoUnit_inv]

private lemma unitHomEquiv_symm_comp_app_one {X : Scheme.{0}} (U : X.Opens) (M : X.Modules)
    (s : (SheafOfModules.unit (X.ringCatSheaf.over U)).sections)
    (e : SheafOfModules.unit (X.ringCatSheaf.over U) ⟶ M.over U) :
    let r : Γ(X, U) := s.val (op (Over.mk (𝟙 U)))
    let m : Γ(M, U) := (e.val.app (op (Over.mk (𝟙 U)))) (1 : Γ(X, U))
    ((((SheafOfModules.unit (X.ringCatSheaf.over U)).unitHomEquiv.symm s ≫ e).val.app
        (op (Over.mk (𝟙 U)))) (1 : Γ(X, U)) : Γ(M, U)) = r • m := by
  intro r m
  let S_over := X.ringCatSheaf.over U
  let f : SheafOfModules.unit S_over ⟶ SheafOfModules.unit S_over :=
    (SheafOfModules.unit S_over).unitHomEquiv.symm s
  have h1 : ((f.val.app (op (Over.mk (𝟙 U)))) (1 : Γ(X, U)) : Γ(X, U)) = r :=
    congrArg (fun t : (SheafOfModules.unit S_over).sections => t.val (op (Over.mk (𝟙 U))))
      ((SheafOfModules.unit S_over).unitHomEquiv.apply_symm_apply s)
  have h2 : ((e.val.app (op (Over.mk (𝟙 U)))) (r • (1 : Γ(X, U))) : Γ(M, U)) = r • m :=
    (e.val.app (op (Over.mk (𝟙 U)))).hom.map_smul r (1 : Γ(X, U))
  have h3 : r • (1 : Γ(X, U)) = r := mul_one r
  exact (congrArg (e.val.app (op (Over.mk (𝟙 U)))) (h1.trans h3.symm)).trans h2

private lemma zero_over_app_one {X : Scheme.{0}} (U : X.Opens) (M : X.Modules) :
    (((0 : SheafOfModules.unit (X.ringCatSheaf.over U) ⟶ M.over U).val.app
      (op (Over.mk (𝟙 U)))) (1 : Γ(X, U)) : Γ(M, U)) = 0 := rfl

private lemma sub_over_app_one {X : Scheme.{0}} (U : X.Opens) (M : X.Modules)
    (f g : SheafOfModules.unit (X.ringCatSheaf.over U) ⟶ M.over U) :
    (((f - g).val.app (op (Over.mk (𝟙 U)))) (1 : Γ(X, U)) : Γ(M, U)) =
      ((f.val.app (op (Over.mk (𝟙 U)))) (1 : Γ(X, U)) : Γ(M, U)) -
        ((g.val.app (op (Over.mk (𝟙 U)))) (1 : Γ(X, U)) : Γ(M, U)) := rfl

private lemma comp_comp_sum_assoc {C : Type*} [Category C] [Preadditive C]
    {M₁ M₂ M₃ M₄ M₅ M₆ : C} {ι : Type*} (s : Finset ι)
    (a : M₁ ⟶ M₂) (b : M₂ ⟶ M₃) (c : ι → (M₃ ⟶ M₄)) (d : M₄ ⟶ M₅) (e : ι → (M₅ ⟶ M₆)) :
    a ≫ b ≫ (∑ k ∈ s, c k ≫ d ≫ e k) = ∑ k ∈ s, (a ≫ b ≫ c k ≫ d) ≫ e k := by
  rw [Preadditive.comp_sum, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun k _ => by simp only [Category.assoc]

private lemma comp_comp_comp_inv_hom {C : Type*} [Category C]
    {M₁ M₂ M₃ M₄ M₅ : C} (a : M₁ ⟶ M₂) (b : M₂ ⟶ M₃) (c : M₃ ⟶ M₄) (e : M₅ ≅ M₄) :
    (a ≫ b ≫ c ≫ e.inv) ≫ e.hom = a ≫ b ≫ c := by
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma map_sub_ite_aux {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) (hsub : ∀ {X Y : C} (f g : X ⟶ Y), F.map (f - g) = F.map f - F.map g)
    (hzero : ∀ {X Y : C}, F.map (0 : X ⟶ Y) = 0)
    {M₀ M₁ : C} {N₀ : D} (u : N₀ ⟶ F.obj M₀)
    (f : M₀ ⟶ M₁) (m : M₀ ⟶ M₀) (p q : Prop) [Decidable p] [Decidable q] :
    (if p then u ≫ F.map f else 0) - (if q then u ≫ F.map m ≫ F.map f else 0) =
      u ≫ F.map ((if p then f else 0) - (if q then m ≫ f else 0)) := by
  rw [hsub, Preadditive.comp_sub]
  congr 1
  · split_ifs
    · rfl
    · rw [hzero, Limits.comp_zero]
  · split_ifs
    · rw [F.map_comp]
    · rw [hzero, Limits.comp_zero]

private lemma sub_comp_assoc_aux {C : Type*} [Category C] [Preadditive C]
    {M₁ M₂ M₃ M₄ : C} (u : M₁ ⟶ M₂) (a : M₂ ⟶ M₃) (m : M₂ ⟶ M₂) (b c : M₃ ⟶ M₄) :
    (u ≫ a) ≫ b - (u ≫ m ≫ a) ≫ c = u ≫ (a ≫ b - m ≫ a ≫ c) := by
  rw [Preadditive.comp_sub, Category.assoc, Category.assoc, Category.assoc]

private lemma cotangentChartArrow_eq_aux {P : Scheme.{0}} (Ω T : P.Modules)
    (U : P.Opens) (j : Fin 6)
    (frame : SheafOfModules.free (R := (U : Scheme).ringCatSheaf) {i : Fin 6 // i ≠ j} ≅
      (Scheme.Modules.restrictFunctor U.ι).obj Ω)
    (ρk : Fin 6 → (Ω ⟶ T))
    (hUnit : (SheafOfModules.unit (U : Scheme).ringCatSheaf : (U : Scheme).Modules) =
      (Scheme.Modules.overEquiv U).functor.obj (SheafOfModules.unit (P.ringCatSheaf.over U)))
    (ellOver : SheafOfModules.unit (P.ringCatSheaf.over U) ⟶ T.over U)
    (mulOver : {i : Fin 6 // i ≠ j} →
      (SheafOfModules.unit (P.ringCatSheaf.over U) ⟶ SheafOfModules.unit (P.ringCatSheaf.over U)))
    (hcomp : ∀ (i : {i : Fin 6 // i ≠ j}) (k : Fin 6),
      (T.restrictAppTopIso U).hom
        (((SheafOfModules.ιFree (R := (U : Scheme).ringCatSheaf) i ≫
            frame.hom ≫ (Scheme.Modules.restrictFunctor U.ι).map (ρk k)).val.app (op ⊤))
          (1 : Γ((U : Scheme), ⊤))) =
      (((if k = i.1 then ellOver else 0) -
          (if k = j then mulOver i ≫ ellOver else 0)).val.app (op (Over.mk (𝟙 U))))
        (1 : Γ(P, U))) :
    (∑ k : Fin 6,
      (Scheme.Modules.restrictFunctor U.ι).map (ρk k) ≫
        ((Scheme.Modules.overFunctorEquiv U).app T).inv ≫
        Sigma.ι (fun (_ : Fin 6) => (Scheme.Modules.overEquiv U).functor.obj (T.over U)) k) =
      frame.inv ≫ Sigma.desc fun i : {i : Fin 6 // i ≠ j} =>
        eqToHom hUnit ≫
          (((Scheme.Modules.overEquiv U).functor.map ellOver ≫
            Sigma.ι (fun (_ : Fin 6) => (Scheme.Modules.overEquiv U).functor.obj (T.over U)) i.1) -
          ((Scheme.Modules.overEquiv U).functor.map (mulOver i) ≫
            (Scheme.Modules.overEquiv U).functor.map ellOver ≫
            Sigma.ι (fun (_ : Fin 6) => (Scheme.Modules.overEquiv U).functor.obj (T.over U)) j)) := by
  let E := Scheme.Modules.overEquiv U
  let W := Scheme.Modules.restrictFunctor U.ι
  let O_U : (U : Scheme).Modules := SheafOfModules.unit (U : Scheme).ringCatSheaf
  let TLoc : (U : Scheme).Modules := E.functor.obj (T.over U)
  let iOT : TLoc ≅ W.obj T := (Scheme.Modules.overFunctorEquiv U).app T
  change (∑ k : Fin 6, W.map (ρk k) ≫ iOT.inv ≫ Sigma.ι (fun _ : Fin 6 => TLoc) k) =
      frame.inv ≫ Sigma.desc fun i : {i : Fin 6 // i ≠ j} =>
        eqToHom hUnit ≫
          ((E.functor.map ellOver ≫ Sigma.ι (fun _ : Fin 6 => TLoc) i.1) -
          (E.functor.map (mulOver i) ≫ E.functor.map ellOver ≫
            Sigma.ι (fun _ : Fin 6 => TLoc) j))
  refine eq_inv_comp_of_hom_comp_eq frame ?_
  refine Cofan.IsColimit.hom_ext
    (SheafOfModules.isColimitFreeCofan (R := (U : Scheme).ringCatSheaf) {i : Fin 6 // i ≠ j})
    _ _ fun i => ?_
  let ιi : O_U ⟶ (SheafOfModules.free (R := (U : Scheme).ringCatSheaf) {i : Fin 6 // i ≠ j} :
      (U : Scheme).Modules) := SheafOfModules.ιFree (R := (U : Scheme).ringCatSheaf) i
  change ιi ≫ _ = ιi ≫ _
  have hdesc : ιi ≫
      Sigma.desc (f := fun _ : {i : Fin 6 // i ≠ j} => O_U) (fun i' : {i : Fin 6 // i ≠ j} =>
        (eqToHom hUnit ≫
          ((E.functor.map ellOver ≫ Sigma.ι (fun _ : Fin 6 => TLoc) i'.1) -
            (E.functor.map (mulOver i') ≫ E.functor.map ellOver ≫
              Sigma.ι (fun _ : Fin 6 => TLoc) j)) : O_U ⟶ ∐ fun _ : Fin 6 => TLoc)) =
      (eqToHom hUnit ≫
        ((E.functor.map ellOver ≫ Sigma.ι (fun _ : Fin 6 => TLoc) i.1) -
          (E.functor.map (mulOver i) ≫ E.functor.map ellOver ≫
            Sigma.ι (fun _ : Fin 6 => TLoc) j)) : O_U ⟶ ∐ fun _ : Fin 6 => TLoc) :=
    Sigma.ι_comp_desc (f := fun _ : {i : Fin 6 // i ≠ j} => O_U) _ i
  refine Eq.trans ?_ hdesc.symm
  have hpush : ιi ≫ frame.hom ≫
      (∑ k : Fin 6, W.map (ρk k) ≫ iOT.inv ≫ Sigma.ι (fun _ : Fin 6 => TLoc) k) =
      ∑ k : Fin 6, (ιi ≫ frame.hom ≫ W.map (ρk k) ≫ iOT.inv) ≫
        Sigma.ι (fun _ : Fin 6 => TLoc) k :=
    comp_comp_sum_assoc Finset.univ ιi frame.hom (fun k => W.map (ρk k)) iOT.inv
      (fun k => Sigma.ι (fun _ : Fin 6 => TLoc) k)
  have hterm : ∀ k : Fin 6,
      ιi ≫ frame.hom ≫ W.map (ρk k) ≫ iOT.inv =
      (if k = i.1 then (eqToHom hUnit ≫ E.functor.map ellOver : O_U ⟶ TLoc) else 0) -
        (if k = j then (eqToHom hUnit ≫ E.functor.map (mulOver i) ≫ E.functor.map ellOver : O_U ⟶ TLoc) else 0) := by
    intro k
    apply (cancel_mono iOT.hom).mp
    refine (comp_comp_comp_inv_hom ιi frame.hom (W.map (ρk k)) iOT).trans ?_
    have hRHS : ((if k = i.1 then (eqToHom hUnit ≫ E.functor.map ellOver : O_U ⟶ TLoc) else 0) -
          (if k = j then (eqToHom hUnit ≫ E.functor.map (mulOver i) ≫ E.functor.map ellOver : O_U ⟶ TLoc) else 0)) =
        eqToHom hUnit ≫ E.functor.map ((if k = i.1 then ellOver else 0) -
          (if k = j then mulOver i ≫ ellOver else 0)) :=
      map_sub_ite_aux E.functor (fun f g => overEquiv_map_sub U f g) (overEquiv_map_zero U)
        (eqToHom hUnit) ellOver (mulOver i) (k = i.1) (k = j)
    refine Eq.trans ?_ (congrArg (· ≫ iOT.hom) hRHS.symm)
    apply unitHom_eq_of_top_eq
    apply (ConcreteCategory.bijective_of_isIso (T.restrictAppTopIso U).hom).1
    exact (hcomp i k).trans (eval_over_restrictAppTopIso U T hUnit _).symm
  have hsum := sum_two_terms_eq i.1 j
    (fun k => ιi ≫ frame.hom ≫ W.map (ρk k) ≫ iOT.inv)
    (eqToHom hUnit ≫ E.functor.map ellOver : O_U ⟶ TLoc)
    (eqToHom hUnit ≫ E.functor.map (mulOver i) ≫ E.functor.map ellOver : O_U ⟶ TLoc) hterm
  exact hpush.trans (hsum.trans (sub_comp_assoc_aux (eqToHom hUnit) (E.functor.map ellOver)
    (E.functor.map (mulOver i)) (Sigma.ι (fun _ : Fin 6 => TLoc) i.1)
    (Sigma.ι (fun _ : Fin 6 => TLoc) j)))

private def ρk_global (k : Fin 6) :
    (letI : (Proj A).Over (Spec (CommRingCat.of ℂ)) :=
      ⟨Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom
        (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom)⟩
     (Proj A).relativeDifferentials ℂ) ⟶ Proj.twistingSheaf A (-1 : ℤ) :=
  let P : Scheme := Proj A
  let f : P ⟶ Spec (CommRingCat.of ℂ) :=
    Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom
      (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom)
  letI : P.Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩
  (P.relativeDifferentialsHomEquiv ℂ (Proj.twistingSheaf A (-1 : ℤ))).symm
    (relativePresheafDerivationAsSchemeDerivation P f (Proj.twistingSheaf A (-1 : ℤ))
      (projEulerDerivation k))

private def chartRatioSection (j : Fin 6) (i : {i : Fin 6 // i ≠ j}) :
    (SheafOfModules.unit ((Proj A : Scheme).ringCatSheaf.over
      (Proj.basicOpen A (MvPolynomial.X j)))).sections :=
  let P : Scheme := Proj A
  let U := Proj.basicOpen A (MvPolynomial.X j)
  let S_over := P.ringCatSheaf.over U
  let awayRatio : HomogeneousLocalization.Away A (MvPolynomial.X j) :=
    if _ : i.1 = j then 1 else
      HomogeneousLocalization.Away.mk A
        ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X j)).2
          (MvPolynomial.isHomogeneous_X (R := ℂ) j))
        1 (MvPolynomial.X i.1)
        ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X i.1)).2
          (MvPolynomial.isHomogeneous_X (R := ℂ) i.1))
  let ratio : P.ringCatSheaf.1.obj (op U) :=
    (Proj.awayToSection A (MvPolynomial.X j)).hom awayRatio
  (SheafOfModules.unit S_over).val.sectionsMk
    (fun X => (P.ringCatSheaf.1.map (op X.unop.hom)).hom ratio)
    (by
      intro X Y g
      change ((P.ringCatSheaf.1.map (op X.unop.hom) ≫ P.ringCatSheaf.1.map (op g.unop.left)).hom ratio) = _
      rw [← Functor.map_comp]; congr 1)

private def chartMulOver (j : Fin 6) (i : {i : Fin 6 // i ≠ j}) :
    SheafOfModules.unit ((Proj A : Scheme).ringCatSheaf.over
      (Proj.basicOpen A (MvPolynomial.X j))) ⟶
    SheafOfModules.unit ((Proj A : Scheme).ringCatSheaf.over
      (Proj.basicOpen A (MvPolynomial.X j))) :=
  (SheafOfModules.unit _).unitHomEquiv.symm (chartRatioSection j i)

private def chartTwistFrame (j : Fin 6) :
    SheafOfModules.free
        (R := (Proj A : Scheme).ringCatSheaf.over
          (Proj.basicOpen A (MvPolynomial.X j))) PUnit ≅
      (Proj.twistingSheaf A (-1 : ℤ)).over (Proj.basicOpen A (MvPolynomial.X j)) :=
  TauCeti.SheafOfModules.freePUnitIsoUnit
      ((Proj A : Scheme).ringCatSheaf.over
        (Proj.basicOpen A (MvPolynomial.X j))) ≪≫
    Proj.twistingSheaf.chartIso (-1 : ℤ) (MvPolynomial.X j)
      ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X j)).2
        (MvPolynomial.isHomogeneous_X (R := ℂ) j))
      (Proj.basicOpen A (MvPolynomial.X j)) le_rfl

private def chartEllOver (j : Fin 6) :
    SheafOfModules.unit ((Proj A : Scheme).ringCatSheaf.over
      (Proj.basicOpen A (MvPolynomial.X j))) ⟶
    (Proj.twistingSheaf A (-1 : ℤ)).over (Proj.basicOpen A (MvPolynomial.X j)) :=
  SheafOfModules.ιFree PUnit.unit ≫ (chartTwistFrame j).hom

private lemma chartTwistFrame_spec (j : Fin 6)
    (y : Proj.basicOpen A (MvPolynomial.X j))
    [Ideal.IsPrime y.1.asHomogeneousIdeal.toIdeal] :
    (Scheme.Modules.trivializationGenerator (Proj.twistingSheaf A (-1 : ℤ))
      (chartTwistFrame j)).1 y =
      Localization.mk 1 ⟨MvPolynomial.X j, y.2⟩ := by
  let f : MvPolynomial (Fin 6) ℂ := MvPolynomial.X j
  have hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 f).2 (MvPolynomial.isHomogeneous_X ℂ j)
  let U := Proj.basicOpen A f
  let c := Proj.twistingSheaf.chartIso (-1 : ℤ) f hf U le_rfl
  have hframe : chartTwistFrame j =
      TauCeti.SheafOfModules.freePUnitIsoUnit _ ≪≫ c := rfl
  rw [hframe]
  have hcoord : Scheme.Modules.trivializationCoordinateIso
        (Proj.twistingSheaf A (-1 : ℤ))
        (TauCeti.SheafOfModules.freePUnitIsoUnit _ ≪≫ c) = c.symm :=
    Scheme.Modules.trivializationCoordinateIso_freePUnitIsoUnit_trans _ c
  have hgen : Scheme.Modules.trivializationGenerator (Proj.twistingSheaf A (-1 : ℤ))
        (TauCeti.SheafOfModules.freePUnitIsoUnit _ ≪≫ c) =
      Proj.twistingSheaf.chartGenerator (-1 : ℤ) f hf U le_rfl := by
    change (Scheme.Modules.trivializationCoordinateIso (Proj.twistingSheaf A (-1 : ℤ))
        (TauCeti.SheafOfModules.freePUnitIsoUnit _ ≪≫ c)).inv.val.app
        (op (Over.mk (𝟙 U))) (1 : Γ(Proj A, U)) = _
    rw [hcoord]
    change c.hom.val.app (op (Over.mk (𝟙 U))) _ = _
    rw [Proj.twistingSheaf.chartIso_hom_app_apply]
    simp only [Proj.twistingSheaf.chartSectionsLinearEquiv_apply, one_smul]; rfl
  change (Scheme.Modules.trivializationGenerator (Proj.twistingSheaf A (-1 : ℤ))
      (TauCeti.SheafOfModules.freePUnitIsoUnit _ ≪≫ c)).1 y = _
  rw [hgen, Proj.twistingSheaf.chartGenerator_apply]
  simp [f]

private lemma cotangentChart_lhs_pt (j : Fin 6) (i : {i : Fin 6 // i ≠ j}) (k : Fin 6)
    (y : Proj.basicOpen A (MvPolynomial.X j)) :
    let P : Scheme := Proj A
    let T : P.Modules := Proj.twistingSheaf A (-1 : ℤ)
    let U := Proj.basicOpen A (MvPolynomial.X j)
    let W := Scheme.Modules.restrictFunctor U.ι
    let _ := y.1.isPrime
    (((T.restrictAppTopIso U).hom
        (((SheafOfModules.ιFree (R := (U : Scheme).ringCatSheaf) i ≫
            (cotangentChartFrame j).hom ≫ W.map (ρk_global k)).val.app (op ⊤))
          (1 : Γ((U : Scheme), ⊤)))).val y) =
      ((if k = i.1 then (1 : Localization y.1.asHomogeneousIdeal.toIdeal.primeCompl) else 0) -
          (if k = j then Localization.mk (MvPolynomial.X i.1) ⟨MvPolynomial.X j, y.2⟩ else 0)) *
        Localization.mk 1 ⟨MvPolynomial.X j, y.2⟩ := by
  intro P T U W _
  let f : P ⟶ Spec (CommRingCat.of ℂ) :=
    Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom
      (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom)
  let _ : P.Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩
  let Ω : P.Modules := P.relativeDifferentials ℂ
  have hnat_top : (T.restrictAppTopIso U).hom
        (((W.map (ρk_global k)).app ⊤)
          (((cotangentChartFrame j).hom.val.app (op ⊤))
            (((SheafOfModules.ιFree (R := (U : Scheme).ringCatSheaf) i).val.app (op ⊤))
              (1 : Γ((U : Scheme), ⊤))))) =
      (ρk_global k).app U ((Ω.restrictAppTopIso U).hom
        (((cotangentChartFrame j).hom.val.app (op ⊤))
          (((SheafOfModules.ιFree (R := (U : Scheme).ringCatSheaf) i).val.app (op ⊤))
            (1 : Γ((U : Scheme), ⊤))))) :=
    ConcreteCategory.congr_hom
      (Scheme.Modules.restrictFunctor_map_app_restrictAppTopIso_hom (ρk_global k) U)
      (((cotangentChartFrame j).hom.val.app (op ⊤))
        (((SheafOfModules.ιFree (R := (U : Scheme).ringCatSheaf) i).val.app (op ⊤))
          (1 : Γ((U : Scheme), ⊤))))
  change ((T.restrictAppTopIso U).hom
      (((W.map (ρk_global k)).app ⊤)
        (((cotangentChartFrame j).hom.val.app (op ⊤))
          (((SheafOfModules.ιFree (R := (U : Scheme).ringCatSheaf) i).val.app (op ⊤))
            (1 : Γ((U : Scheme), ⊤)))))).val y = _
  rw [hnat_top]
  have hframe := Classical.choose_spec (cotangentLocalFrame j) i
  have hfree_eq :
      (((SheafOfModules.ιFree (R := (U : Scheme).ringCatSheaf) i).val.app (op ⊤))
        (1 : Γ((U : Scheme), ⊤))) =
      (SheafOfModules.freeSection (R := (U : Scheme).ringCatSheaf) i).eval (op ⊤) := rfl
  rw [hfree_eq]
  have htop_eq : (Ω.restrictAppTopIso U).hom
        (((cotangentChartFrame j).hom.val.app (op ⊤))
          ((SheafOfModules.freeSection (R := (U : Scheme).ringCatSheaf) i).eval (op ⊤))) =
      (P.universalDerivation ℂ).d (X := op U)
        ((Proj.basicOpenIsoAway A (MvPolynomial.X j) (m := 1)
          (f_deg := MvPolynomial.isHomogeneous_X (R := ℂ) j) (hm := by decide)).hom
          (HomogeneousLocalization.Away.mk A (MvPolynomial.isHomogeneous_X (R := ℂ) j) 1
            (MvPolynomial.X i.1) (by simpa using MvPolynomial.isHomogeneous_X (R := ℂ) i.1))) := by
    rw [Scheme.Modules.restrictAppTopIso_hom]
    change (Ω.presheaf.map (eqToHom U.ι_image_top.symm).op)
      ((Ω.restrictAppIso U.ι ⊤).hom
        (((Classical.choose (cotangentLocalFrame j)).hom.val.app (op ⊤))
          ((SheafOfModules.freeSection (R := (U : Scheme).ringCatSheaf) i).eval (op ⊤)))) = _
    rw [hframe]
    exact presheaf_map_eqToHom_mp Ω U.ι_image_top _
  change (((ρk_global k).app U ((Ω.restrictAppTopIso U).hom
      (((cotangentChartFrame j).hom.val.app (op ⊤))
        ((SheafOfModules.freeSection (R := (U : Scheme).ringCatSheaf) i).eval (op ⊤))))).val y) = _
  rw [htop_eq]
  have hderiv : (ρk_global k).app U ((P.universalDerivation ℂ).d (X := op U)
        ((Proj.basicOpenIsoAway A (MvPolynomial.X j) (m := 1)
          (f_deg := MvPolynomial.isHomogeneous_X (R := ℂ) j) (hm := by decide)).hom
          (HomogeneousLocalization.Away.mk A (MvPolynomial.isHomogeneous_X (R := ℂ) j) 1
            (MvPolynomial.X i.1) (by simpa using MvPolynomial.isHomogeneous_X (R := ℂ) i.1)))) =
      (projEulerDerivation k).d (X := op U)
        ((Proj.awayToSection A (MvPolynomial.X j)).hom
          (HomogeneousLocalization.Away.mk A
            ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X j)).2
              (MvPolynomial.isHomogeneous_X (R := ℂ) j))
            1 (MvPolynomial.X i.1)
            ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X i.1)).2
              (MvPolynomial.isHomogeneous_X (R := ℂ) i.1)))) := by
    have happ := congrArg (fun D => D.d (X := op U)
        ((Proj.awayToSection A (MvPolynomial.X j)).hom
          (HomogeneousLocalization.Away.mk A
            ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X j)).2
              (MvPolynomial.isHomogeneous_X (R := ℂ) j))
            1 (MvPolynomial.X i.1)
            ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X i.1)).2
              (MvPolynomial.isHomogeneous_X (R := ℂ) i.1)))))
      ((P.relativeDifferentialsHomEquiv ℂ T).apply_symm_apply
        (relativePresheafDerivationAsSchemeDerivation P f T (projEulerDerivation k)))
    rw [Scheme.relativeDifferentialsHomEquiv_apply] at happ
    exact happ
  rw [hderiv]
  exact projEulerDerivation_chartRatio i.1 j k y

private lemma cotangentChart_rhs_pt (j : Fin 6) (i : {i : Fin 6 // i ≠ j}) (k : Fin 6)
    (y : Proj.basicOpen A (MvPolynomial.X j)) :
    let P : Scheme := Proj A
    let T : P.Modules := Proj.twistingSheaf A (-1 : ℤ)
    let U := Proj.basicOpen A (MvPolynomial.X j)
    let _ := y.1.isPrime
    (((((if k = i.1 then chartEllOver j else 0) -
        (if k = j then chartMulOver j i ≫ chartEllOver j else 0)).val.app
          (op (Over.mk (𝟙 U)))) (1 : Γ(P, U)) : Γ(T, U)).val y) =
      ((if k = i.1 then (1 : Localization y.1.asHomogeneousIdeal.toIdeal.primeCompl) else 0) -
          (if k = j then Localization.mk (MvPolynomial.X i.1) ⟨MvPolynomial.X j, y.2⟩ else 0)) *
        Localization.mk 1 ⟨MvPolynomial.X j, y.2⟩ := by
  intro P T U _
  refine (congrArg (fun s : Γ(T, U) => s.val y) (sub_over_app_one U T _ _)).trans ?_
  change (((if k = i.1 then chartEllOver j else 0).val.app (op (Over.mk (𝟙 U))) (1 : Γ(P, U)) : Γ(T, U)).val y) -
    (((if k = j then chartMulOver j i ≫ chartEllOver j else 0).val.app (op (Over.mk (𝟙 U))) (1 : Γ(P, U)) : Γ(T, U)).val y) = _
  have hell_y : ((((chartEllOver j).val.app (op (Over.mk (𝟙 U))) (1 : Γ(P, U)) : Γ(T, U))).val y) =
      Localization.mk 1 ⟨MvPolynomial.X j, y.2⟩ :=
    (congrArg (fun s : Γ(T, U) => s.val y)
      (trivializationGenerator_eq_ιFree T U (chartTwistFrame j)).symm).trans
      (chartTwistFrame_spec j y)
  have hterm1 : (((if k = i.1 then chartEllOver j else 0).val.app (op (Over.mk (𝟙 U))) (1 : Γ(P, U)) : Γ(T, U)).val y) =
      (if k = i.1 then 1 else 0) * Localization.mk 1 ⟨MvPolynomial.X j, y.2⟩ := by
    by_cases h : k = i.1
    · subst h; simp [hell_y]
    · simp only [h, ↓reduceIte, zero_mul]
      exact congrArg (fun s : Γ(T, U) => s.val y) (zero_over_app_one U T)
  have hterm2 : (((if k = j then chartMulOver j i ≫ chartEllOver j else 0).val.app (op (Over.mk (𝟙 U))) (1 : Γ(P, U)) : Γ(T, U)).val y) =
      (if k = j then Localization.mk (MvPolynomial.X i.1) ⟨MvPolynomial.X j, y.2⟩ else 0) *
        Localization.mk 1 ⟨MvPolynomial.X j, y.2⟩ := by
    by_cases h : k = j
    · subst h
      simp only [↓reduceIte]
      have hsmul := unitHomEquiv_symm_comp_app_one U T (chartRatioSection k i) (chartEllOver k)
      refine (congrArg (fun s : Γ(T, U) => s.val y) hsmul).trans ?_
      change (((chartRatioSection k i).val (op (Over.mk (𝟙 U))) : Γ(P, U)).val y).val *
        ((((chartEllOver k).val.app (op (Over.mk (𝟙 U))) (1 : Γ(P, U)) : Γ(T, U))).val y) = _
      rw [hell_y]
      refine congrArg (· * Localization.mk 1 ⟨MvPolynomial.X k, y.2⟩) ?_
      have hne : i.1 ≠ k := i.2
      have hsec : ((chartRatioSection k i).val (op (Over.mk (𝟙 U))) : Γ(P, U)) =
          (Proj.awayToSection A (MvPolynomial.X k)).hom
            (HomogeneousLocalization.Away.mk A
              ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X k)).2
                (MvPolynomial.isHomogeneous_X (R := ℂ) k))
              1 (MvPolynomial.X i.1)
              ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X i.1)).2
                (MvPolynomial.isHomogeneous_X (R := ℂ) i.1))) := by
        let awayVal : HomogeneousLocalization.Away A (MvPolynomial.X k) :=
          if _ : i.1 = k then 1 else
            HomogeneousLocalization.Away.mk A
              ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X k)).2
                (MvPolynomial.isHomogeneous_X (R := ℂ) k))
              1 (MvPolynomial.X i.1)
              ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X i.1)).2
                (MvPolynomial.isHomogeneous_X (R := ℂ) i.1))
        let ratioVal : Γ(P, U) := (Proj.awayToSection A (MvPolynomial.X k)).hom awayVal
        have hid : (P.presheaf.map (𝟙 (op U))) ratioVal = ratioVal :=
          ConcreteCategory.congr_hom (P.presheaf.map_id (op U)) ratioVal
        refine hid.trans ?_
        exact congrArg (Proj.awayToSection A (MvPolynomial.X k)).hom (by simp [awayVal, hne])
      rw [hsec]
      refine (Proj.val_awayToSection_mk_apply ..).trans ?_
      apply Localization.mk_eq_mk_iff.2 (Localization.r_of_eq (by simp))
    · simp only [h, ↓reduceIte, zero_mul]
      exact congrArg (fun s : Γ(T, U) => s.val y) (zero_over_app_one U T)
  rw [hterm1, hterm2, sub_mul]

private lemma cotangentChartArrow_eq (j : Fin 6) :
    (∑ k : Fin 6,
      (Scheme.Modules.restrictFunctor (Proj.basicOpen A (MvPolynomial.X j)).ι).map (ρk_global k) ≫
        ((Scheme.Modules.overFunctorEquiv (Proj.basicOpen A (MvPolynomial.X j))).app
          (Proj.twistingSheaf A (-1 : ℤ))).inv ≫
        Sigma.ι (fun (_ : Fin 6) =>
          (Scheme.Modules.overEquiv (Proj.basicOpen A (MvPolynomial.X j))).functor.obj
            ((Proj.twistingSheaf A (-1 : ℤ)).over (Proj.basicOpen A (MvPolynomial.X j)))) k) =
      (cotangentChartFrame j).inv ≫ cotangentChartLocalArrow j :=
  cotangentChartArrow_eq_aux
    (letI : (Proj A).Over (Spec (CommRingCat.of ℂ)) :=
      ⟨Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom
        (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom)⟩
     (Proj A).relativeDifferentials ℂ)
    (Proj.twistingSheaf A (-1 : ℤ))
    (Proj.basicOpen A (MvPolynomial.X j)) j
    (cotangentChartFrame j)
    ρk_global (chartUnitEq j) (chartEllOver j) (chartMulOver j)
    (fun i k => Subtype.ext (funext fun y =>
      (cotangentChart_lhs_pt j i k y).trans (cotangentChart_rhs_pt j i k y).symm))

private lemma cotangentMapGlues_aux {P : Scheme.{0}} (Ω T : P.Modules)
    (U : Fin 6 → P.Opens) (hU : ⨆ j : Fin 6, U j = ⊤)
    (ρk : Fin 6 → (Ω ⟶ T))
    (target : ∀ j : Fin 6,
      (Scheme.Modules.restrictFunctor (U j).ι).obj Ω ⟶
        (∐ fun (_ : Fin 6) => (Scheme.Modules.overEquiv (U j)).functor.obj (T.over (U j))))
    (hchart : ∀ j : Fin 6,
      (∑ k : Fin 6, (Scheme.Modules.restrictFunctor (U j).ι).map (ρk k) ≫
        ((Scheme.Modules.overFunctorEquiv (U j)).app T).inv ≫
          Sigma.ι (fun (_ : Fin 6) =>
            (Scheme.Modules.overEquiv (U j)).functor.obj (T.over (U j))) k) = target j) :
    ∃! ρ : Ω ⟶ (∐ fun (_ : Fin 6) => T),
      ∀ j : Fin 6,
        let E := Scheme.Modules.overEquiv (U j)
        let W := Scheme.Modules.restrictFunctor (U j).ι
        ∃ iCot :
            (∐ fun (_ : Fin 6) => E.functor.obj (T.over (U j))) ≅ W.obj (∐ fun (_ : Fin 6) => T),
          (∀ k : Fin 6,
            Sigma.ι (fun (_ : Fin 6) => E.functor.obj (T.over (U j))) k ≫ iCot.hom =
              ((Scheme.Modules.overFunctorEquiv (U j)).app T).hom ≫
                W.map (Sigma.ι (fun (_ : Fin 6) => T) k)) ∧
          (W.map ρ ≫ iCot.inv = target j) := by
  let ρ : Ω ⟶ (∐ fun (_ : Fin 6) => T) := ∑ k : Fin 6, ρk k ≫ Sigma.ι (fun _ : Fin 6 => T) k
  refine ⟨ρ, ?_, ?_⟩
  · intro j
    refine ⟨restrictSigmaIso (U j) T, restrictSigmaIso_ι (U j) T, ?_⟩
    exact (restrict_sum_comp_inv (U j) Ω T ρk (restrictSigmaIso (U j) T)
      (restrictSigmaIso_ι (U j) T)).trans (hchart j)
  · intro ρ' hρ'
    refine Scheme.Modules.hom_ext_of_iSup_eq_top U hU fun j => ?_
    obtain ⟨iCot', hiCot'k, hEq'⟩ := hρ' j
    have hWρ : (Scheme.Modules.restrictFunctor (U j).ι).map ρ ≫ iCot'.inv = target j :=
      (restrict_sum_comp_inv (U j) Ω T ρk iCot' hiCot'k).trans (hchart j)
    exact (cancel_mono iCot'.inv).mp (hEq'.trans hWρ.symm)

set_option maxHeartbeats 400000 in
/-- The unique global cotangent Euler map whose restrictions to the six standard Proj charts
send each differential of a coordinate ratio to its native Euler column. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_map_glues"]
theorem cotangentMapGlues :
    let P : Scheme := Proj A
    let T := Proj.twistingSheaf A (-1 : ℤ)
    let S := (∐ fun (_ : Fin 6) => T)
    let f : P ⟶ Spec (CommRingCat.of ℂ) :=
      Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom
        (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom)
    let Ω : P.Modules :=
      letI : P.Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩
      P.relativeDifferentials ℂ
    ∃! ρ : Ω ⟶ S,
      ∀ j : Fin 6,
        let U := Proj.basicOpen A (MvPolynomial.X j)
        let E := Scheme.Modules.overEquiv U
        let W := Scheme.Modules.restrictFunctor U.ι
        ∃ iCot :
            (∐ fun (_ : Fin 6) => E.functor.obj (T.over U)) ≅ W.obj S,
          (∀ k : Fin 6,
            Sigma.ι (fun (_ : Fin 6) => E.functor.obj (T.over U)) k ≫ iCot.hom =
              ((Scheme.Modules.overFunctorEquiv U).app T).hom ≫
                W.map (Sigma.ι (fun (_ : Fin 6) => T) k)) ∧
          (W.map ρ ≫ iCot.inv =
            (cotangentChartFrame j).inv ≫ cotangentChartLocalArrow j) :=
  cotangentMapGlues_aux
    (letI : (Proj A).Over (Spec (CommRingCat.of ℂ)) :=
      ⟨Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom
        (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom)⟩
     (Proj A).relativeDifferentials ℂ)
    (Proj.twistingSheaf A (-1 : ℤ))
    (fun j : Fin 6 => Proj.basicOpen A (MvPolynomial.X j))
    proj_mvPolynomial_iSup_basicOpen_X_eq_top
    ρk_global
    (fun j => (cotangentChartFrame j).inv ≫ cotangentChartLocalArrow j)
    cotangentChartArrow_eq

end HodgeAtoms
