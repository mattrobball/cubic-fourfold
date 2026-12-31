module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.factor_map

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms


set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

open CategoryTheory.Limits IsLocalRing Opposite
/-- When the entire stable map lands in the fixed variety, the original marked source gives a shape with only free slots. -/
theorem bigJFixed_whole_shape
    (Y F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    (m : ℕ) (G : MarkedMapObject Y.over.hom (𝟙 S) (m+1))
    (hs : G.of.obj.IsStableMap)
    (h : Set.range (G.of.obj.map ≫ pullback.fst _ _) ⊆ Set.range i.left) :
    ∃ g, IsBigJFixedShape Y F i G g := by
  obtain ⟨g,hg⟩ := bigJFixed_factor_map Y F i G h
  let C := G.of.obj.curve
  have w : g ≫ F.over.hom = C.toBase ≫ 𝟙 S := by
    rw [← Over.w i,← Category.assoc,hg,Category.assoc,pullback.condition,← Category.assoc,G.of.obj.w]
  let f := pullback.lift g C.toBase w
  let P : PrestableMap (pullback.snd F.over.hom (𝟙 S)) (m+1) := ⟨C,f,pullback.lift_snd ..⟩
  let A : MarkedMapObject F.over.hom (𝟙 S) (m+1) := ⟨⟨P,G.of.property⟩⟩
  let u := pullback.map F.over.hom (𝟙 S) Y.over.hom (𝟙 S) i.left (𝟙 S) (𝟙 S)
    (by simp only [Category.comp_id, Over.w]) (by simp)
  have hu : u ≫ pullback.snd Y.over.hom (𝟙 S) = pullback.snd F.over.hom (𝟙 S) := by
    simp [u]
  have eq : P.postcomp u hu = G.of.obj := by
    have e : f ≫ u = G.of.obj.map := by
      apply pullback.hom_ext
      · simp [f,u,hg]
      · rw [Category.assoc,hu,pullback.lift_snd,G.of.obj.w]
    have hw := (P.postcomp u hu).w
    change (⟨G.of.obj.curve, f ≫ u, hw⟩ : PrestableMap (pullback.snd Y.over.hom (𝟙 S)) (m+1)) = G.of.obj
    suffices ∀ (t : C.total ⟶ pullback Y.over.hom (𝟙 S))
        (ht : t = G.of.obj.map) (wt : t ≫ pullback.snd _ _ = C.toBase),
        (⟨C,t,wt⟩ : PrestableMap (pullback.snd Y.over.hom (𝟙 S)) (m+1)) = G.of.obj from
      this _ e hw
    intro t ht wt
    subst t
    rfl
  have hsA : A.of.obj.IsStableMap := PrestableMap.IsStableMap.of_postcomp (F := P) u hu
    (by rw [eq]; exact hs)
  obtain ⟨d,β,hβ,top⟩ := bigJFixed_point_degree F (m+1) A hsA
  refine ⟨⟨m,d,id,fun _ => 0⟩, (IsBigJFixedShape_iff Y F i G _).mpr ?_⟩
  refine ⟨A,𝟙 C.total,hsA,⟨β,hβ,top⟩,inferInstance,Category.id_comp _,?_,Category.comp_id _,?_,
    fun _ => ∅,?_,?_,?_⟩
  · change 𝟙 C.total ≫ _ = f ≫ pullback.fst _ _ ≫ i.left
    rw [Category.id_comp,← Category.assoc,pullback.lift_fst,hg]
  · have : ConnectedSpace C.total := GeometricallyConnected.connectedSpace_of_subsingleton C.toBase
    have all : (G.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i.left = Set.univ :=
      Set.eq_univ_of_forall fun x => h ⟨x,rfl⟩
    rw [all,connectedComponentIn_univ,PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.eq_univ_of_forall fun x => ⟨x,rfl⟩
  · intro _ _ _
    exact disjoint_bot_left
  · exact Set.eq_univ_of_forall fun x => Or.inl ⟨x,rfl⟩
  · intro j
    let L := Finset.univ.filter fun a : Fin m => id a = j
    have hL : L = {j} := by ext; simp [L]
    have hh : L.card = 1 := by rw [hL]; rfl
    dsimp only
    split_ifs with hj
    · refine ⟨rfl,?_⟩
      have he (a : Fin L.card) : L.orderEmbOfFin rfl a = j :=
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem L rfl a)).2
      change C.marking j.castSucc ≫ 𝟙 _ =
        C.marking (L.orderEmbOfFin rfl ⟨0,by omega⟩).castSucc
      rw [he,Category.comp_id]
    · exact False.elim (hj ⟨hh,rfl⟩)

end HodgeAtoms
