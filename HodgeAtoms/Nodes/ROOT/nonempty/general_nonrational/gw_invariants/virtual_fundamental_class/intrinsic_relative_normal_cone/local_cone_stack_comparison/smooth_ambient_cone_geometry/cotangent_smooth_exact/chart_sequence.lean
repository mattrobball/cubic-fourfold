module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Relative
import StacksFrontier.AlgebraicGeometry.DeRham.SmoothFormsLocalKunneth
import StacksFrontier.AlgebraicGeometry.DeRham.DeRhamFormsToRelative
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Etale
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison
import StacksFrontier.AlgebraicGeometry.Smooth.SmoothFormallySmoothTag
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.conormal_exact

public section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Opposite
open Stacks.AlgebraicGeometry.Scheme.Hom (relativeDifferentials universalRelativeDerivation
  toRelativeDifferentials relativeDifferentialsMap IsRelativeDifferentialsMap)

namespace HodgeAtoms.Stack

universe u

/-- If an isomorphism of sheaves of modules sends a section `x` to `y`, its inverse sends `y`
to `x`. -/
private theorem inv_app_of_hom_app {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (U : X.Opens)
    (x : M.val.obj (op U)) (y : N.val.obj (op U)) (h : e.hom.val.app (op U) x = y) :
    e.inv.val.app (op U) y = x := by
  subst h
  exact congrArg (fun φ : M ⟶ M => φ.val.app (op U) x) e.hom_inv_id

/-- Two maps out of the sheaf of relative differentials of a morphism agree when they agree on
the differentials of all local functions. -/
private theorem hom_ext_of_d {X S : Scheme.{u}} (q : X ⟶ S) {M : X.Modules}
    {α β : relativeDifferentials q ⟶ M}
    (h : ∀ (U : X.Opens) (s : Γ(X, U)),
      α.val.app (op U) ((universalRelativeDerivation q).d (X := op U) s) =
        β.val.app (op U) ((universalRelativeDerivation q).d (X := op U) s)) : α = β := by
  apply Stacks.AlgebraicGeometry.Scheme.Hom.eq_of_postcomp_eq_universalRelativeDerivation q
  ext U s
  exact h U.unop s

/-- The two sheaves of relative differentials over a ring agree, compatibly with the
differentials of local functions. -/
@[blueprint "HodgeAtoms.Stack.exists_iso_relativeDifferentials"]
theorem exists_iso_relativeDifferentials {R : Type u} [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (q : X ⟶ Spec (.of R)) (hq : q = X ↘ Spec (.of R)) :
    ∃ e : relativeDifferentials q ≅ X.relativeDifferentials R,
      ∀ (U : X.Opens) (s : Γ(X, U)),
        e.hom.val.app (op U) ((universalRelativeDerivation q).d (X := op U) s) =
          (X.universalDerivation R).d (X := op U) s := by
  obtain ⟨e₂, h₂⟩ := schemeDifferentialPair_overSpec_iso_relativeDifferentials X q hq
  let e₁ : relativeDifferentials q ≅ (schemeDifferentialPair q).1 :=
    Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise
      (Stacks.AlgebraicGeometry.inverseImageStructureMap q)
  have h₁ : (universalRelativeDerivation q).postcomp e₁.hom.val = (schemeDifferentialPair q).2 :=
    Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise_compatible
      (Stacks.AlgebraicGeometry.inverseImageStructureMap q)
  refine ⟨e₁ ≪≫ e₂, fun U s => ?_⟩
  exact (congrArg (fun x => e₂.hom.val.app (op U) x)
    (PresheafOfModulesOfCommRing.Derivation.congr_d h₁ s)).trans (h₂ (op U) s)

/-- Under the comparisons of the two models of the differentials, the cotangent map is the
canonical map of relative differentials. -/
private theorem cotangentMap_square (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (w : X ⟶ Y) [w.IsOver (Spec (.of R))]
    (eY : relativeDifferentials (Y ↘ Spec (.of R)) ≅ Y.relativeDifferentials R)
    (hY : ∀ (U : Y.Opens) (s : Γ(Y, U)),
      eY.hom.val.app (op U) ((universalRelativeDerivation (Y ↘ Spec (.of R))).d (X := op U) s) =
        (Y.universalDerivation R).d (X := op U) s)
    (eX : relativeDifferentials (w ≫ (Y ↘ Spec (.of R))) ≅ X.relativeDifferentials R)
    (hX : ∀ (U : X.Opens) (s : Γ(X, U)),
      eX.hom.val.app (op U)
          ((universalRelativeDerivation (w ≫ (Y ↘ Spec (.of R)))).d (X := op U) s) =
        (X.universalDerivation R).d (X := op U) s) :
    (Scheme.Modules.pullback w).map eY.hom ≫ TauCeti.AlgebraicGeometry.cotangentMap R w =
      relativeDifferentialsMap w (Y ↘ Spec (.of R)) (w ≫ (Y ↘ Spec (.of R))) (𝟙 _)
        (Category.comp_id _).symm ≫ eX.hom := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction w
  have key : IsRelativeDifferentialsMap w (Y ↘ Spec (.of R)) (w ≫ (Y ↘ Spec (.of R)))
      ((Scheme.Modules.pullback w).map eY.hom ≫
        TauCeti.AlgebraicGeometry.cotangentMap R w ≫ eX.inv) := by
    intro U a
    have hhom : adj.homEquiv _ _ ((Scheme.Modules.pullback w).map eY.hom ≫
          TauCeti.AlgebraicGeometry.cotangentMap R w ≫ eX.inv) =
        eY.hom ≫ (adj.homEquiv _ _ (TauCeti.AlgebraicGeometry.cotangentMap R w) ≫
          (Scheme.Modules.pushforward w).map eX.inv) :=
      (adj.homEquiv_naturality_left _ _).trans
        (congrArg (eY.hom ≫ ·) (adj.homEquiv_naturality_right _ _))
    have h1 : (adj.homEquiv _ _ (TauCeti.AlgebraicGeometry.cotangentMap R w)).val.app (op U)
          ((Y.universalDerivation R).d (X := op U) a) =
        (X.universalDerivation R).d (X := op (w ⁻¹ᵁ U)) (w.app U a) :=
      (congrArg (fun φ => φ.val.app (op U) ((Y.universalDerivation R).d (X := op U) a))
        (TauCeti.AlgebraicGeometry.pullbackPushforwardAdjunction_homEquiv_cotangentMap R w)).trans
        ((congrArg (fun D => D.d (X := op U) a)
          (Y.relativeDifferentialsHomEquiv_symm_fac R
            (TauCeti.AlgebraicGeometry.pushforwardDerivation R w (X.universalDerivation R)))).trans
          (TauCeti.AlgebraicGeometry.pushforwardDerivation_d R w (X.universalDerivation R) U a))
    have h2 := inv_app_of_hom_app eX (w ⁻¹ᵁ U) _ _ (hX (w ⁻¹ᵁ U) (w.app U a))
    refine (congrArg (fun φ : relativeDifferentials (Y ↘ Spec (.of R)) ⟶
      (Scheme.Modules.pushforward w).obj (relativeDifferentials (w ≫ (Y ↘ Spec (.of R)))) =>
        φ.val.app (op U)
          ((universalRelativeDerivation (Y ↘ Spec (.of R))).d (X := op U) a)) hhom).trans ?_
    exact (congrArg (fun x => ((Scheme.Modules.pushforward w).map eX.inv).val.app (op U)
        ((adj.homEquiv _ _ (TauCeti.AlgebraicGeometry.cotangentMap R w)).val.app (op U) x))
          (hY U a)).trans
      ((congrArg (fun x => ((Scheme.Modules.pushforward w).map eX.inv).val.app (op U) x) h1).trans
        h2)
  have hmap := (Stacks.AlgebraicGeometry.Scheme.Hom.isRelativeDifferentialsMap_iff_eq w
    (Y ↘ Spec (.of R)) (w ≫ (Y ↘ Spec (.of R))) (𝟙 _) (Category.comp_id _).symm _).mp key
  rw [← hmap]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- For a smooth morphism `w : X ⟶ Y` over `Spec R` with `Y ≅ Spec B`, the cotangent map
`w^* Ω_{Y/R} ⟶ Ω_{X/R}` followed by the map `Ω_{X/R} ⟶ Ω_{X/B}` with `d x ↦ d x` is a short
exact sequence. -/
@[blueprint "HodgeAtoms.Stack.shortExact_cotangentMap_of_smooth"]
theorem shortExact_cotangentMap_of_smooth {R B : Type u} [CommRing R] [CommRing B]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [X.Over (Spec (.of B))]
    (w : X ⟶ Y) [w.IsOver (Spec (.of R))] [Smooth w] (eY : Y ≅ Spec (.of B))
    (hw : w ≫ eY.hom = X ↘ Spec (.of B))
    (θ : X.relativeDifferentials R ⟶ X.relativeDifferentials B)
    (hθ : ∀ (U : X.Opens) (s : Γ(X, U)),
      θ.val.app (op U) ((X.universalDerivation R).d (X := op U) s) =
        (X.universalDerivation B).d (X := op U) s) :
    ∃ h : TauCeti.AlgebraicGeometry.cotangentMap R w ≫ θ = 0,
      (ShortComplex.mk (TauCeti.AlgebraicGeometry.cotangentMap R w) θ h).ShortExact := by
  obtain ⟨eX, hX⟩ := exists_iso_relativeDifferentials (R := R) X (w ≫ (Y ↘ Spec (.of R)))
    (comp_over w (Spec (.of R)))
  obtain ⟨eYR, hY⟩ := exists_iso_relativeDifferentials (R := R) Y (Y ↘ Spec (.of R)) rfl
  obtain ⟨eQ, hQ⟩ := exists_iso_relativeDifferentials (R := B) X (w ≫ eY.hom) hw
  haveI : IsIso (toRelativeDifferentials w eY.hom) :=
    Stacks.AlgebraicGeometry.Scheme.Hom.isIso_toRelativeDifferentials_of_etale w eY.hom
  let t := asIso (toRelativeDifferentials w eY.hom)
  have hK := Stacks.AlgebraicGeometry.Scheme.Hom.shortExact_relativeDifferentialsShortComplex w
    (Y ↘ Spec (.of R)) (Stacks.Smooth.formallySmoothScheme_of_smooth w)
  refine HodgeAtoms.shortExact_exists_of_component_isos _
    (TauCeti.AlgebraicGeometry.cotangentMap R w) θ
    ((Scheme.Modules.pullback w).mapIso eYR) eX (t.symm ≪≫ eQ)
    (cotangentMap_square R w eYR hY eX hX) ?_ hK
  apply hom_ext_of_d
  intro U s
  have ht := inv_app_of_hom_app t U _ _
    (Stacks.AlgebraicGeometry.Scheme.Hom.toRelativeDifferentials_app_d w eY.hom U s)
  have hs := Stacks.AlgebraicGeometry.Scheme.Hom.toRelativeDifferentials_app_d w
    (Y ↘ Spec (.of R)) U s
  have hl := (congrArg (fun x => θ.val.app (op U) x) (hX U s)).trans (hθ U s)
  have hr := (congrArg (fun x => eQ.hom.val.app (op U) (t.inv.val.app (op U) x)) hs).trans
    ((congrArg (fun x => eQ.hom.val.app (op U) x) ht).trans (hQ U s))
  exact hl.trans hr.symm

end HodgeAtoms.Stack
