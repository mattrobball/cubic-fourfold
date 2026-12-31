module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Functoriality
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.DifferentialMap
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist

public section
open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules
open Stacks.AlgebraicGeometry.Scheme.Hom (relativeDifferentials universalRelativeDerivation
  relativeDifferentialsMap relativeDifferentialsMap_app_d)
namespace HodgeAtoms.Stack

theorem newMarkingLine_relative_map {X Y S T : Scheme.{0}} (g : Y ⟶ X)
    (p : X ⟶ S) (q : Y ⟶ T) (a : T ⟶ S) (h : g ≫ p = q ≫ a)
    (U : X.Opens) (V : Y.Opens) (hV : V ≤ g ⁻¹ᵁ U) (x : Γ(X, U)) :
    (relativeDifferentialsMap g p q a h).app V (g.pullbackSectionsLE (relativeDifferentials p)
      U V hV ((universalRelativeDerivation p).d x)) =
      (universalRelativeDerivation q).d (g.appLE U V hV x) := by
  let F := relativeDifferentialsMap g p q a h
  let s := (universalRelativeDerivation p).d x
  have hfull : F.app _ (g.pullbackSections _ U s) = (universalRelativeDerivation q).d (g.app U x) :=
    (pullbackPushforwardAdjunction_homEquiv_app_apply g F U s).symm.trans
      (relativeDifferentialsMap_app_d a h U x)
  let i := homOfLE hV
  refine (congrArg (F.app V) (g.pullbackSectionsLE_apply _ U V hV s)).trans ?_
  refine (PresheafOfModules.naturality_apply F.val i.op (g.pullbackSections _ U s)).trans ?_
  exact (congrArg ((relativeDifferentials q).presheaf.map i.op) hfull).trans
    ((universalRelativeDerivation q).d_map i.op (g.app U x)).symm

theorem newMarkingLine_sections {X : Scheme.{0}} (U : X.Opens) (M N : X.Modules)
    (e : (pullback U.ι).obj M ≅ (pullback U.ι).obj N) :
    ∃ θ : ∀ W : X.Opens, W ≤ U → Γ(M, W) → Γ(N, W),
      (∀ (W : X.Opens) (hW : W ≤ U) (r : Γ(X, W)) (s : Γ(M, W)),
        θ W hW (r • s) = r • θ W hW s) ∧
      (∀ (W W' : X.Opens) (hW : W ≤ U) (i : W' ⟶ W) (s : Γ(M, W)),
        θ W' (i.le.trans hW) (M.presheaf.map i.op s) = N.presheaf.map i.op (θ W hW s)) ∧
      (∀ (W : X.Opens) (hW : W ≤ U), Function.Surjective (θ W hW)) ∧
      ∀ (A : X.Opens) (m : Γ(M, A)) (n : Γ(N, A)),
        e.hom.app _ (U.ι.pullbackSections M A m) = U.ι.pullbackSections N A n →
        ∀ (W : X.Opens) (i : W ⟶ A) (hW : W ≤ U),
          θ W hW (M.presheaf.map i.op m) = N.presheaf.map i.op n := by
  classical
  have bij (P : X.Modules) (W : X.Opens) (hW : W ≤ U) :
      Function.Bijective (U.ι.pullbackSections P W) :=
    U.ι.bijective_pullbackSections_of_le_opensRange P W (by rwa [Scheme.Opens.opensRange_ι])
  let θ (W : X.Opens) (hW : W ≤ U) (m : Γ(M, W)) :=
    ((bij N W hW).2 (e.hom.app _ (U.ι.pullbackSections M W m))).choose
  have spec (W : X.Opens) (hW : W ≤ U) (m : Γ(M, W)) :
      U.ι.pullbackSections N W (θ W hW m) = e.hom.app _ (U.ι.pullbackSections M W m) :=
    ((bij N W hW).2 _).choose_spec
  have compat (A : X.Opens) (m : Γ(M, A)) (n : Γ(N, A))
      (h : e.hom.app _ (U.ι.pullbackSections M A m) = U.ι.pullbackSections N A n)
      (W : X.Opens) (i : W ⟶ A) (hW : W ≤ U) :
      θ W hW (M.presheaf.map i.op m) = N.presheaf.map i.op n := by
    apply (bij N W hW).1
    rw [spec W hW, ← Scheme.Hom.pullbackSections_restrict, ← Scheme.Hom.pullbackSections_restrict, ← h]
    exact PresheafOfModules.naturality_apply e.hom.val _ _
  refine ⟨θ, ?_, fun W W' hW i m => compat W m _ (spec W hW m).symm W' i (i.le.trans hW), ?_, compat⟩
  · intro W hW r s
    apply (bij N W hW).1
    rw [spec W hW, map_smulₛₗ (U.ι.pullbackSections M W), map_smulₛₗ (U.ι.pullbackSections N W), Hom.app_smul, spec W hW]
  · intro W hW n
    obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso
      (e.hom.app (U.ι ⁻¹ᵁ W))).2 (U.ι.pullbackSections N W n)
    obtain ⟨m, hm⟩ := (bij M W hW).2 y
    exact ⟨m, (bij N W hW).1 ((spec W hW m).trans ((congrArg _ hm).trans hy))⟩

theorem newMarkingLine_base_differentials {R : Type} [CommRing R] (X : Scheme.{0})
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

end HodgeAtoms.Stack
