module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso
public import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import StacksFrontier.AlgebraicGeometry.Duality.CompactGeneration.StandardModel
import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DualizingTwistChart

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (derivedStructureSheaf pullback)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n

/-- A map of modules is an isomorphism when every point lies in the image of an open immersion along
which its pullback is an isomorphism. -/
theorem isIso_of_forall_exists_openImmersion {X : Scheme.{u}} {F G : X.Modules} (w : F ⟶ G)
    (h : ∀ x : X, ∃ (U : Scheme.{u}) (k : U ⟶ X), IsOpenImmersion k ∧ (∃ y, k y = x) ∧
      IsIso ((pullback k).map w)) : IsIso w := by
  choose U k hk hx hw using h
  refine (Scheme.Modules.isIso_iff_of_isOpenCover_opensRange k ?_ w).mpr hw
  refine TopologicalSpace.IsOpenCover.mk (eq_top_iff.mpr fun x _ => ?_)
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩

/-- A trace that differs from a universal trace by an isomorphism of the shifted sheaves is
universal. -/
theorem bijective_of_map_comp_eq {S C : Scheme.{u}} (f : C ⟶ S) {ω ω' : DerivedCategory C.Modules}
    (t₀ : R[f].obj ω' ⟶ derivedStructureSheaf S)
    (ht₀ : ∀ K : DerivedCategory C.Modules,
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj K).IsQuasicoherent) →
      Function.Bijective (fun s : K ⟶ ω' => R[f].map s ≫ t₀))
    (τ : R[f].obj ω ⟶ derivedStructureSheaf S) (v : ω ⟶ ω') (hv : IsIso v)
    (h : R[f].map v ≫ t₀ = τ) (K : DerivedCategory C.Modules)
    (hK : ∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj K).IsQuasicoherent) :
    Function.Bijective (fun s : K ⟶ ω => R[f].map s ≫ τ) := by
  have h1 : (fun s : K ⟶ ω => R[f].map s ≫ τ) =
      (fun s : K ⟶ ω' => R[f].map s ≫ t₀) ∘ (fun s : K ⟶ ω => s ≫ v) := by
    funext s
    change _ = R[f].map (s ≫ v) ≫ t₀
    rw [Functor.map_comp, Category.assoc, h]
  rw [h1]
  exact (ht₀ K hK).comp ⟨fun _ _ h2 => (cancel_mono v).mp h2, fun s => ⟨s ≫ inv v, by
    change (s ≫ inv v) ≫ v = s
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩⟩

/-- Compare a trace that factors through a closed subscheme of a space with a universal trace against
a universal trace of the subscheme: there is a map of the two sheaves that carries one trace to the
other, and it carries some map out of the direct image to the given factor. -/
theorem exists_map_comp_eq_of_universal {C P S : Scheme.{u}} (f : C ⟶ S) (i : C ⟶ P) (p : P ⟶ S)
    (hi : i ≫ p = f) [CompactSpace C] [QuasiSeparatedSpace C]
    [CompactSpace P] [QuasiSeparatedSpace P] {L M : C.Modules}
    (hL : SheafOfModules.isInvertible C L) (hM : SheafOfModules.isInvertible C M)
    (t₀ : R[f].obj ((D[C, -1]).obj M) ⟶ derivedStructureSheaf S)
    (ht₀ : ∀ K : DerivedCategory C.Modules,
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj K).IsQuasicoherent) →
      Function.Bijective (fun s : K ⟶ (D[C, -1]).obj M => R[f].map s ≫ t₀))
    {W : DerivedCategory P.Modules} (τP : R[p].obj W ⟶ derivedStructureSheaf S)
    (hP : ∀ K : DerivedCategory P.Modules,
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor P.Modules i).obj K).IsQuasicoherent) →
      Function.Bijective (fun s : K ⟶ W => R[p].map s ≫ τP))
    (κ : R[i].obj ((D[C, -1]).obj L) ⟶ W)
    (τ : R[f].obj ((D[C, -1]).obj L) ⟶ derivedStructureSheaf S)
    (hτ : τ = (Scheme.Modules.derivedPushforwardCompIso f i p hi).hom.app _ ≫ R[p].map κ ≫ τP) :
    ∃ w : L ⟶ M, R[f].map ((D[C, -1]).map w) ≫ t₀ = τ ∧
      ∃ κ' : R[i].obj ((D[C, -1]).obj M) ⟶ W, R[i].map ((D[C, -1]).map w) ≫ κ' = κ := by
  have : SheafOfModules.isInvertible C L := hL
  have : SheafOfModules.isInvertible C M := hM
  have hqL := Stacks.Duality.isQuasicoherent_homology_singleFunctor_obj_of_degree L inferInstance (-1)
  have hqM := Stacks.Duality.isQuasicoherent_homology_singleFunctor_obj_of_degree M inferInstance (-1)
  let ρ := Scheme.Modules.derivedPushforwardCompIso f i p hi
  obtain ⟨v, hv⟩ := (ht₀ _ hqL).surjective τ
  obtain ⟨w, rfl⟩ := (D[C, -1]).map_surjective v
  let QL : Stacks.Duality.quasiCoherentDerivedCategory C := ⟨(D[C, -1]).obj L, hqL⟩
  let QM : Stacks.Duality.quasiCoherentDerivedCategory C := ⟨(D[C, -1]).obj M, hqM⟩
  obtain ⟨κ', hκ'⟩ := (hP (R[i].obj ((D[C, -1]).obj M)) (Stacks.Duality.StandardModel.isQuasicoherent_homology_derivedPushforward i QM)).surjective (ρ.inv.app _ ≫ t₀)
  refine ⟨w, hv, κ', (hP (R[i].obj ((D[C, -1]).obj L)) (Stacks.Duality.StandardModel.isQuasicoherent_homology_derivedPushforward i QL)).injective ?_⟩
  change R[p].map κ' ≫ τP = _ at hκ'
  change R[f].map ((D[C, -1]).map w) ≫ t₀ = τ at hv
  have h1 : R[p].map (R[i].map ((D[C, -1]).map w)) ≫ ρ.inv.app ((D[C, -1]).obj M) =
      ρ.inv.app ((D[C, -1]).obj L) ≫ R[f].map ((D[C, -1]).map w) := ρ.inv.naturality _
  rw [Functor.map_comp, Category.assoc, hκ', reassoc_of% h1, hv, hτ]
  exact Iso.inv_hom_id_app_assoc ρ _ _

end HodgeAtoms
