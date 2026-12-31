module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.genus_zero_acyclic_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.genus_zero_nonneg_globally_generated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.epi_of_geometric_fiber_epi
import HodgeAtoms.Nodes.def.stack_layer.genus_zero.pullback

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- The evaluation map `π^* π_* M → M` pulled back along a commutative square is the evaluation
map of the pulled back family composed with the base change map. -/
private theorem counit_pushforwardBaseChange {C S C' T : Scheme.{u}} {p : C' ⟶ C} {πₛ : C' ⟶ T}
    {π : C ⟶ S} {s : T ⟶ S} (w : CommSq p πₛ π s) (M : C.Modules) :
    let E := (Scheme.Modules.pushforward π).obj M
    let ev := (Scheme.Modules.pullbackPushforwardAdjunction π).counit.app M
    let bc := (Scheme.Modules.pushforwardBaseChange w).app M
    let evₛ := (Scheme.Modules.pullbackPushforwardAdjunction πₛ).counit.app
      ((Scheme.Modules.pullback p).obj M)
    (Scheme.Modules.pullbackComp p π).inv.app E ≫ (Scheme.Modules.pullback p).map ev =
      (Scheme.Modules.pullbackCongr w.w).hom.app E ≫
      (Scheme.Modules.pullbackComp πₛ s).inv.app E ≫
      (Scheme.Modules.pullback πₛ).map bc ≫ evₛ := by
  intro E ev bc evₛ
  refine Scheme.Modules.pullback_hom_ext fun U x => ?_
  have hL := Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections p π ev (𝟙 _) U x
  have hev_x : ev.app (π ⁻¹ᵁ U) (π.pullbackSections E U x) = x := by
    have h1 := Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply π ev U x
    rw [Adjunction.homEquiv_unit, Adjunction.right_triangle_components] at h1
    exact h1.symm
  have hLHS : ((Scheme.Modules.pullbackComp p π).inv.app E ≫
      (Scheme.Modules.pullback p).map ev).app ((p ≫ π) ⁻¹ᵁ U)
        ((p ≫ π).pullbackSections E U x) =
      p.pullbackSections M (π ⁻¹ᵁ U) x := by
    rw [Category.comp_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hL
    exact hL.trans (congrArg (p.pullbackSections M (π ⁻¹ᵁ U)) hev_x)
  have hevₛ_y : ∀ y : Γ((Scheme.Modules.pushforward πₛ).obj ((Scheme.Modules.pullback p).obj M),
      s ⁻¹ᵁ U),
      evₛ.app (πₛ ⁻¹ᵁ (s ⁻¹ᵁ U)) (πₛ.pullbackSections _ (s ⁻¹ᵁ U) y) = y := by
    intro y
    have h1 := Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply πₛ evₛ (s ⁻¹ᵁ U) y
    rw [Adjunction.homEquiv_unit, Adjunction.right_triangle_components] at h1
    exact h1.symm
  have hR2 := Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections πₛ s bc evₛ U x
  have hBCx := Scheme.Modules.pushforwardBaseChange_app_app_pullbackSections w M U x
  have hOpenEq : (p ≫ π) ⁻¹ᵁ U = (πₛ ≫ s) ⁻¹ᵁ U := by rw [w.w]
  have hR : ((Scheme.Modules.pullbackCongr w.w).hom.app E ≫
      (Scheme.Modules.pullbackComp πₛ s).inv.app E ≫
      (Scheme.Modules.pullback πₛ).map bc ≫ evₛ).app ((p ≫ π) ⁻¹ᵁ U)
        ((p ≫ π).pullbackSections E U x) =
      p.pullbackSections M (π ⁻¹ᵁ U) x := by
    have hR1 := Scheme.Hom.pullbackSectionsLE_congr (p ≫ π) E U ((p ≫ π) ⁻¹ᵁ U) le_rfl w.w x
    rw [Scheme.Hom.pullbackSectionsLE_self] at hR1
    have hhomEq : (homOfLE (by simp [← w.w] : (p ≫ π) ⁻¹ᵁ U ≤ (πₛ ≫ s) ⁻¹ᵁ U) :
        (p ≫ π) ⁻¹ᵁ U ⟶ (πₛ ≫ s) ⁻¹ᵁ U) = eqToHom hOpenEq := Subsingleton.elim _ _
    have hR1' : ((Scheme.Modules.pullbackCongr w.w).hom.app E).app ((p ≫ π) ⁻¹ᵁ U)
        ((p ≫ π).pullbackSections E U x) =
        ((Scheme.Modules.pullback (πₛ ≫ s)).obj E).presheaf.map
          (eqToHom hOpenEq).op ((πₛ ≫ s).pullbackSections E U x) := by
      simpa only [Scheme.Hom.pullbackSectionsLE_apply, hhomEq] using hR1
    let ψ := (Scheme.Modules.pullbackComp πₛ s).inv.app E ≫
      (Scheme.Modules.pullback πₛ).map bc ≫ evₛ
    have hnat := PresheafOfModules.naturality_apply ψ.val
      (eqToHom hOpenEq).op ((πₛ ≫ s).pullbackSections E U x)
    have hstep1 : ((Scheme.Modules.pullbackCongr w.w).hom.app E ≫ ψ).app ((p ≫ π) ⁻¹ᵁ U)
          ((p ≫ π).pullbackSections E U x) =
        ((Scheme.Modules.pullback p).obj M).presheaf.map (eqToHom hOpenEq).op
          (ψ.app ((πₛ ≫ s) ⁻¹ᵁ U) ((πₛ ≫ s).pullbackSections E U x)) := by
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hR1']
      exact hnat
    have hstep2 : ψ.app ((πₛ ≫ s) ⁻¹ᵁ U) ((πₛ ≫ s).pullbackSections E U x) =
        ((Scheme.Modules.pullback p).obj M).presheaf.map
          (eqToHom (by rw [← Scheme.Hom.comp_preimage, ← w.w, Scheme.Hom.comp_preimage])).op
          (p.pullbackSections M (π ⁻¹ᵁ U) x) :=
      hR2.trans ((hevₛ_y _).trans hBCx)
    refine hstep1.trans ((congrArg _ hstep2).trans ?_)
    rw [← ((Scheme.Modules.pullback p).obj M).presheaf.map_comp_apply]
    generalize (eqToHom (by rw [← Scheme.Hom.comp_preimage, ← w.w,
      Scheme.Hom.comp_preimage]) : πₛ ⁻¹ᵁ (s ⁻¹ᵁ U) ⟶ p ⁻¹ᵁ (π ⁻¹ᵁ U)).op ≫
      (eqToHom hOpenEq).op = fOpen
    rw [Subsingleton.elim fOpen (𝟙 _)]
    exact ConcreteCategory.congr_hom
      (((Scheme.Modules.pullback p).obj M).presheaf.map_id _) _
  exact hLHS.trans hR.symm

/-- On a genus zero prestable family, the evaluation map of a line bundle of nonnegative degree on
every component is surjective. -/
theorem genusZero_epi_counit {C S : Scheme.{u}} (π : C ⟶ S) [PrestableFamily π]
    (hgenus : Stack.GenusZero π) (L : InvertibleSheaf C)
    (hnonneg : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      ∀ (v : Set ↥(pullback π s)) (hv : v ∈ irreducibleComponents ↥(pullback π s)),
        let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
        let ν := g.fromNormalization
        letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
        0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
          ((InvertibleSheaf.pullback (pullback.fst π s)).obj L))) :
    Epi ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app L.obj) := by
  have hacy := Stack.genusZero_acyclic_pushforward π hgenus L hnonneg
  have : IsProper π := inferInstance
  have : L.obj.IsQuasicoherent := inferInstance
  have : ((Scheme.Modules.pushforward π).obj L.obj).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree _ hacy.1
  have : L.obj.IsFiniteType := by
    obtain ⟨q, -, hq⟩ :=
      (_root_.SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType
        L.obj).mp ((InvertibleSheaf.toFiniteLocallyFree _).obj L).property
    exact q.isFiniteType
  refine epi_of_geometricFiber_epi π ((Scheme.Modules.pullback π).obj
    ((Scheme.Modules.pushforward π).obj L.obj)) L.obj _ fun K _ _ s => ?_
  let p := pullback.fst π s
  let πₛ := pullback.snd π s
  letI : (pullback π s).Over (Spec (.of K)) := ⟨πₛ⟩
  let w : CommSq p πₛ π s := CommSq.mk pullback.condition
  have : PrestableFamily (pullback π s ↘ Spec (.of K)) :=
    inferInstanceAs (PrestableFamily (pullback.snd π s))
  have hgK : Stack.GenusZero (pullback π s ↘ Spec (.of K)) :=
    Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback π s) hgenus
  have hev : Epi ((Scheme.Modules.pullbackPushforwardAdjunction πₛ).counit.app
      ((Scheme.Modules.pullback p).obj L.obj)) :=
    genusZero_nonneg_globallyGenerated (K := K) (X := pullback π s) hgK
      ((InvertibleSheaf.pullback p).obj L) (hnonneg K s)
  have : IsIso ((Scheme.Modules.pushforwardBaseChange w).app L.obj) := hacy.2 s
  have hEq := counit_pushforwardBaseChange w L.obj
  dsimp only at hEq
  have hEpiComp : Epi ((Scheme.Modules.pullbackComp p π).inv.app
        ((Scheme.Modules.pushforward π).obj L.obj) ≫
      (Scheme.Modules.pullback p).map
        ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app L.obj)) := by
    rw [hEq]
    have h1 := epi_comp ((Scheme.Modules.pullback πₛ).map
      ((Scheme.Modules.pushforwardBaseChange w).app L.obj))
      ((Scheme.Modules.pullbackPushforwardAdjunction πₛ).counit.app
        ((Scheme.Modules.pullback p).obj L.obj))
    have h2 := epi_comp ((Scheme.Modules.pullbackComp πₛ s).inv.app
      ((Scheme.Modules.pushforward π).obj L.obj))
      ((Scheme.Modules.pullback πₛ).map ((Scheme.Modules.pushforwardBaseChange w).app L.obj) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction πₛ).counit.app
          ((Scheme.Modules.pullback p).obj L.obj))
    exact epi_comp _ _
  have hFact : (Scheme.Modules.pullback p).map
        ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app L.obj) =
      (Scheme.Modules.pullbackComp p π).hom.app ((Scheme.Modules.pushforward π).obj L.obj) ≫
        ((Scheme.Modules.pullbackComp p π).inv.app ((Scheme.Modules.pushforward π).obj L.obj) ≫
          (Scheme.Modules.pullback p).map
            ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app L.obj)) := by
    rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
  change Epi ((Scheme.Modules.pullback p).map
    ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app L.obj))
  rw [hFact]
  exact epi_comp _ _

end HodgeAtoms
