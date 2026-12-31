module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action
public import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.character_weight_coproduct_is_iso.weight_proj_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.fixed_point_single_weight.section_chart

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory Opposite
open scoped MonObj TensorProduct

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))
local notation "H[" R "]" => MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))
local notation "χ" b => Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)

/-- The value of the torus point of a unit `t` on the character monomial of weight `b` is `t ^ b`,
and its underlying morphism is the spectrum of that algebra point. -/
private theorem torusSectionChart_point {R : Type} [CommRing R] (t : Rˣ) :
    ∃ ev : H[R] →ₐ[R] R,
      (∀ b : ℤ, ev (MonoidAlgebra.single (χ b) (1 : R)) = ((t ^ b : Rˣ) : R)) ∧
      (ClosedPointAction.baseIso.hom ≫ ClosedPointAction.pointsEquiv.symm t :
          (S[R]).asOver (S[R]) ⟶ G[R]).left ≫
        eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
          (TauCeti.SplitTorus.characterGroup (Fin 1))) =
      Spec.map (CommRingCat.ofHom (ev : H[R] →+* R)) := by
  let g' : (S[R]).asOver (S[R]) ⟶ G[R] :=
    ClosedPointAction.baseIso.hom ≫ ClosedPointAction.pointsEquiv.symm t
  refine ⟨(TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := R) (A := R)
    (TauCeti.SplitTorus.characterGroup (Fin 1)) g').ofConv, fun b => ?_, ?_⟩
  · have h1 : TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := R)
        (TauCeti.SplitTorus.characterGroup (Fin 1)) g' (χ 1) = t := by
      refine Units.ext ?_
      refine (TauCeti.DiagonalizableGroup.schemePointsMulEquiv_apply_coe _ g' _).trans ?_
      exact (TauCeti.SplitTorus.schemePointsMulEquiv_apply_coe g' 0).symm.trans
        (congrArg Units.val
          (ClosedPointAction.schemePointsMulEquiv_baseIso_pointsEquiv_symm t))
    have hb : (χ b : Multiplicative (Fin 1 →₀ ℤ)) = (χ 1) ^ b := by
      rw [← ofAdd_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
    refine (TauCeti.DiagonalizableGroup.schemePointsMulEquiv_apply_coe _ g' _).symm.trans ?_
    refine congrArg Units.val ?_
    exact (congrArg (TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := R)
      (TauCeti.SplitTorus.characterGroup (Fin 1)) g') hb).trans
      ((map_zpow _ _ _).trans (congrArg (· ^ b) h1))
  · exact TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv_apply_left_comp
      (TauCeti.SplitTorus.characterGroup (Fin 1)) g'

/-- Transport of a global function on an affine scheme along an equality of schemes. -/
private theorem torusSectionChart_appTop_transport {X W : Scheme} {A : CommRingCat}
    (hW : W = Spec A) (m : X ⟶ W) (a : Γ(Spec A, ⊤)) :
    m.appTop (hW.symm ▸ a) = (m ≫ eqToHom hW).appTop a := by
  subst hW
  simp

/-- Pulling a torus coordinate back along a section `s` whose torus component is the constant point
with algebra map `ev` gives the base-ring image of the value of `ev`. -/
private theorem torusSectionChart_appLE {R : Type} [CommRing R] {X Y W : Scheme}
    (p : X ⟶ S[R]) (hW : W = Spec (CommRingCat.of (H[R])))
    (πG : Y ⟶ W) (s : X ⟶ Y) (ev : H[R] →+* R)
    (hs : s ≫ πG ≫ eqToHom hW = p ≫ Spec.map (CommRingCat.ofHom ev))
    (V : Y.Opens) (U : X.Opens) (e : U ≤ s ⁻¹ᵁ V) (z : H[R]) :
    s.appLE V U e (Y.presheaf.map V.leTop.op
        (πG.appTop (hW.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of (H[R]))).inv z))) =
      ((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app (op U)).hom (ev z) := by
  let _ : X.Over (S[R]) := ⟨p⟩
  have h1 : s.appTop (πG.appTop (hW.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of (H[R]))).inv z)) =
      p.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (ev z)) := by
    have h2 := torusSectionChart_appTop_transport hW (s ≫ πG)
      ((Scheme.ΓSpecIso (CommRingCat.of (H[R]))).inv z)
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h2
    rw [h2, Category.assoc, hs, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    refine congrArg p.appTop ?_
    exact (congrArg (fun f => f z)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ev))).symm
  rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, ← CommRingCat.comp_apply,
    Scheme.Hom.map_appLE]
  exact congrArg (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) h1

/-- For the torus action, the section given by the unit `t` followed by the induced action is, on
the chart over `U`, the affine projective-bundle map of the linear map scaling the weight-`b`
summand by `t ^ b`. -/
@[blueprint "fixed_point_torus_section_chart"]
theorem projectiveBundle_cover_comp_sectionLift_torusAction
    {R : Type} [CommRing R] {X : Scheme} (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)]
    (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq)
    (U : X.affineOpens) (t : Rˣ)
    (T : Γ(E, U) →ₗ[Γ(X, U)] Γ(E, U))
    (hT : Submodule.span Γ(X, U) (Set.range ⇑T) = ⊤)
    (hTD : ∀ (b : ℤ) (y : Γ((D.summand b).toSheafOfModules, U)),
      T (Scheme.Modules.Hom.app (D.summand b).ι U y) =
        ((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app (op (U : X.Opens))).hom
            ((t ^ b : Rˣ) : R) •
          Scheme.Modules.Hom.app (D.summand b).ι U y)
    (h : 𝟙 E.projectiveBundle ≫ E.projectiveBundleπ =
      (E.projectiveBundleπ ≫
        (lift (toUnit (Over.mk p) ≫ ClosedPointAction.pointsEquiv.symm t) (𝟙 (Over.mk p))).left) ≫
        (Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) :
    (projectiveBundleGluingData E).cover.f U ≫
        pullback.lift (𝟙 E.projectiveBundle)
          (E.projectiveBundleπ ≫
            (lift (toUnit (Over.mk p) ≫ ClosedPointAction.pointsEquiv.symm t)
              (𝟙 (Over.mk p))).left) h ≫
          inducedProjectiveBundleAction p E L =
      affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, U))) T hT ≫
        (projectiveBundleGluingData E).cover.f U := by
  classical
  letI : X.Over (S[R]) := ⟨p⟩
  have hG : (G[R]).left = Spec (CommRingCat.of (H[R])) :=
    TauCeti.DiagonalizableGroup.groupScheme_X_left R (TauCeti.SplitTorus.characterGroup (Fin 1))
  have : IsAffine (G[R]).left := by
    rw [hG]
    infer_instance
  have : IsAffineHom (G[R]).hom := isAffineHom_of_isAffine _
  rw [inducedProjectiveBundleAction_eq_inducedProjectiveBundleActionGeneral]
  obtain ⟨ev, hev, hevspec⟩ := torusSectionChart_point t
  let g : 𝟙_ (Over (S[R])) ⟶ G[R] := ClosedPointAction.pointsEquiv.symm t
  let s := (lift (toUnit (Over.mk p) ≫ g) (𝟙 (Over.mk p))).left
  have hs : s ≫ (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)) = 𝟙 X :=
    congrArg CommaMorphism.left (lift_snd (toUnit (Over.mk p) ≫ g) (𝟙 (Over.mk p)))
  have hsG : s ≫ (Over.forget (S[R])).map (fst (G[R]) (Over.mk p)) ≫ eqToHom hG =
      p ≫ Spec.map (CommRingCat.ofHom (ev : H[R] →+* R)) := by
    have h1 : s ≫ (Over.forget (S[R])).map (fst (G[R]) (Over.mk p)) =
        (toUnit (Over.mk p) ≫ g).left :=
      congrArg CommaMorphism.left (lift_fst (toUnit (Over.mk p) ≫ g) (𝟙 (Over.mk p)))
    have h2 : (toUnit (Over.mk p) ≫ g).left =
        p ≫ (ClosedPointAction.baseIso.hom ≫ g).left := by
      let m : Over.mk p ⟶ (S[R]).asOver (S[R]) :=
        toUnit (Over.mk p) ≫ ClosedPointAction.baseIso.inv
      have hm : m.left = p := by
        have hw := Over.w m
        change m.left ≫ Spec.map (CommRingCat.ofHom (algebraMap R R)) = p at hw
        rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id] at hw
        exact (Category.comp_id _).symm.trans hw
      have h3 : m ≫ (ClosedPointAction.baseIso.hom ≫ g) = toUnit (Over.mk p) ≫ g := by
        simp only [m, Category.assoc, Iso.inv_hom_id_assoc]
      exact (congrArg CommaMorphism.left h3).symm.trans
        (congrArg (· ≫ (ClosedPointAction.baseIso.hom ≫ g).left) hm)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eqToHom hG) (h1.trans h2)).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (p ≫ ·) hevspec)
  refine projectiveBundle_cover_comp_sectionLift_inducedAction p E L haq s hs U T hT
    (fun hU ν hν y => ?_) h
  letI : Module Γ(X, U) (E.val.obj (op (U : X.Opens))) :=
    (E.val.obj (op (U : X.Opens))).isModule
  letI : Module R (E.val.obj (op (U : X.Opens))) :=
    Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op (U : X.Opens))).hom
  obtain ⟨ρ, κ, hκ, hL, hrange, hproj⟩ := D.on_affines
  let Ua : {V : X.Opens // IsAffineOpen V} := ⟨(U : X.Opens), U.2⟩
  letI : TauCeti.Comodule R (H[R]) (E.val.obj (op (U : X.Opens))) := ρ Ua
  refine (congrArg ν (hL Ua y).symm).trans ?_
  -- it suffices to treat vectors of one weight
  have hweight : ∀ (b : ℤ) (y' : Γ((D.summand b).toSheafOfModules, U)),
      ν (κ Ua ((ρ Ua).coact (Scheme.Modules.Hom.app (D.summand b).ι (U : X.Opens) y'))) =
        T (Scheme.Modules.Hom.app (D.summand b).ι (U : X.Opens) y') := by
    intro b y'
    let w : E.val.obj (op (U : X.Opens)) := Scheme.Modules.Hom.app (D.summand b).ι (U : X.Opens) y'
    have hw : w ∈ TauCeti.DiagonalizableGroup.weightSpace (E.val.obj (op (U : X.Opens)))
        (CoalgHom.id R (H[R])) (χ b) := by
      have hmem : w ∈ Set.range (Scheme.Modules.Hom.app (D.summand b).ι (U : X.Opens)) :=
        ⟨y', rfl⟩
      rwa [hrange b Ua] at hmem
    have hco : TauCeti.Comodule.coact (R := R) (C := H[R]) w =
        w ⊗ₜ[R] MonoidAlgebra.single (χ b) (1 : R) := by
      have h0 := TauCeti.DiagonalizableGroup.mem_weightSpace.1 hw
      have hid : TensorProduct.map (LinearMap.id : E.val.obj (op (U : X.Opens)) →ₗ[R] _)
          (CoalgHom.id R (H[R])).toLinearMap = LinearMap.id := TensorProduct.map_id
      rwa [hid] at h0
    refine (congrArg (fun x => ν (κ Ua x)) hco).trans ?_
    refine (congrArg ν (hκ Ua w (MonoidAlgebra.single (χ b) (1 : R)))).trans ?_
    refine (map_smulₛₗ ν _ _).trans ?_
    refine (congrArg₂ (fun (c : Γ(X, U)) (v : Γ(E, U)) => c • v)
      (torusSectionChart_appLE p hG _ s (ev : H[R] →+* R) hsG _ (U : X.Opens) hU _)
      (hν w)).trans ?_
    refine Eq.trans ?_ (hTD b y').symm
    exact congrArg (fun r => ((X.baseRingToStructurePresheaf R).app (op (U : X.Opens))).hom r •
      (w : Γ(E, U))) (hev b)
  obtain ⟨supp, -, hsum⟩ :=
    comodule_eq_sum_weightProj_rankOne (R := R) (E.val.obj (op (U : X.Opens))) y
  have hy : y = ∑ b ∈ supp, Scheme.Modules.Hom.app (D.summand b).ι (U : X.Opens)
      (Scheme.Modules.Hom.app (D.projection b) (U : X.Opens) y) :=
    hsum.trans (Finset.sum_congr rfl fun b _ => (hproj b Ua y).symm)
  let Φ : E.val.obj (op (U : X.Opens)) →+ Γ(E, U) :=
    { toFun := fun x => ν (κ Ua ((ρ Ua).coact x))
      map_zero' :=
        (congrArg ν ((congrArg (κ Ua) (map_zero _)).trans (map_zero (κ Ua)))).trans (map_zero ν)
      map_add' := fun x x' =>
        (congrArg ν ((congrArg (κ Ua) (map_add _ x x')).trans (map_add (κ Ua) _ _))).trans
          (map_add ν _ _) }
  change Φ y = T y
  rw [hy]
  refine (map_sum Φ _ _).trans (Eq.trans ?_ (map_sum T _ _).symm)
  exact Finset.sum_congr rfl fun b _ => hweight b _

end HodgeAtoms
