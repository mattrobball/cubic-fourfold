module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.special_point_count
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.exceptional_special_count
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.contracted_component_fibre_special_points
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import Mathlib.Topology.Sober
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.tangent_index.structure_sheaf_unit.pullback_data

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- If expansion changes a geometric fibre, its extra component is contracted by
the map to the target, has three special points, and is the entire exceptional fibre. -/
theorem exceptional_of_extraMark_not_iso {S V : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q (n + 1)) (G : PrestableMap q n)
    (hF : GenusZero F.curve.toBase) (hG : GenusZero G.curve.toBase) (hs : G.IsStableMap)
    (r : F.curve.total ⟶ G.curve.total) (hbase : r ≫ G.curve.toBase = F.curve.toBase)
    (δ : S ⟶ G.curve.total) (hδ : δ ≫ G.curve.toBase = 𝟙 S)
    (hExtra : extraMarkFiberDescription (Nat.succ_pos n) F G (Iso.refl V) r hbase δ hδ)
    (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S) :
    let C' := (F.pullback s).curve
    let C := (G.pullback s).curve
    let rt : C'.total ⟶ C.total :=
      pullback.map F.curve.toBase s G.curve.toBase s r (𝟙 _) (𝟙 _)
        (by simpa using hbase.symm) (by simp)
    ¬ IsIso rt →
      ∃ (E : Set C'.total) (hE : (F.pullback s).IsContractedComponent E),
        C'.marking 0 (IsLocalRing.closedPoint K) ∈ E ∧
        specialPointCount C' hE.mem_irreducibleComponents.1.genericPoint = 3 ∧
        ∃ (p : C.total) (hp : IsClosed ({p} : Set C.total)),
          rt ⁻¹' {p} = E ∧ (rt '' E).Subsingleton ∧
          let U : C.total.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩
          IsIso (pullback.snd rt U.ι) := by
  classical
  intro C' C rt hniso
  have hFs := isStableMap_of_extraMarkFiberDescription (Nat.succ_pos n)
    F G hF hG hs r hbase δ hδ hExtra
  obtain ⟨-, hmapE, -, hmarksE, hgeoAll⟩ :=
    (extraMarkFiberDescription_iff (Nat.succ_pos n) F G (Iso.refl _) r hbase δ hδ).mp hExtra
  have hmapE' : r ≫ G.map = F.map := by simpa using hmapE
  let δt : Spec (.of K) ⟶ C.total :=
    pullback.lift (s ≫ δ) (𝟙 _) (by rw [Category.assoc, hδ, Category.comp_id, Category.id_comp])
  let k := IsLocalRing.closedPoint K
  let p := δt k
  have hgeo := hgeoAll K s
  have hcompat := prestableMap_pullback_compat (F := F) (G := G)
    hbase hmapE' Fin.succ hmarksE s
  have hcase : p ∉ C.toBase.smoothLocus ∨ (∃ i : Fin n, C.marking i k = p) := by
    by_contra hc
    push_neg at hc
    exact hniso (hgeo.isIso_of_smooth_unmarked ⟨hc.1, fun ⟨i, hi⟩ => hc.2 i hi⟩)
  obtain ⟨E, hE, hp, _, hmark0, hpre, hisoU, hmarksC, hAtt, _⟩ :=
    hgeo.exceptional hcase
  have he (x : C'.total) (hx : x ∈ E) : rt x = p :=
    by
      change x ∈ rt ⁻¹' {p}
      have h : rt ⁻¹' {p} = E := hpre
      rwa [h]
  have him : (rt '' E).Subsingleton := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (he x hx).trans (he y hy).symm
  have hrtmap : rt ≫ (G.pullback s).map = (F.pullback s).map := hcompat.1
  have hX : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit C'.total.ringCatSheaf) 1) :=
    hF K s
  haveI : AlgebraicGeometry.IsNoetherian C'.total :=
    Stacks.AlgebraicGeometry.isNoetherian_of_isProper K C'.toBase
  have hctr : (F.pullback s).IsContractedComponent E := by
    refine (PrestableMap.isContractedComponent_iff (F.pullback s)).2 ⟨hE, ?_⟩
    rw [← hrtmap]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact congrArg (G.pullback s).map ((he x hx).trans (he y hy).symm)
  refine ⟨E, hctr, hmark0, ?_, p, hp, hpre, him, hisoU⟩
  apply le_antisymm
  · apply specialPointCount_le_three_of_attachments C' C hX hE p
    · intro i hi
      have h : C'.marking i.succ ≫ rt = C.marking i := hcompat.2 i
      rw [← h]
      exact he (C'.marking i.succ k) hi
    · rcases hcase with h | ⟨i, h⟩
      · exact Or.inl ⟨h, hAtt h⟩
      · exact Or.inr ⟨i, h, (hmarksC i h).2⟩
  · rw [specialPointCount_eq_ncard_of_component hX hE]
    exact contractedComponent_fibre_specialPoint_ncard_ge_three F hF hFs K s hctr

end HodgeAtoms.Stack
