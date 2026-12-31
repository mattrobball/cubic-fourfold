module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_centre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree
public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

/-- A marked family obtained by postcomposition has a branch-free
decomposition on every base change. -/
theorem bigJFixed_pull_centre {S : Scheme.{0}} {Y F : Over S} (i : F ⟶ Y)
    {B V : Over S} {m : ℕ} (G : MarkedMapObject Y.hom B.hom (m+1))
    (P : MarkedMapObject F.hom B.hom (m+1)) (st : P.of.obj.IsStableMap)
    (u : pullback F.hom B.hom ⟶ pullback Y.hom B.hom)
    (hu : u ≫ pullback.snd _ _ = pullback.snd _ _)
    (hi : u ≫ pullback.fst _ _ = pullback.fst _ _ ≫ i.left)
    (he : P.of.obj.postcomp u hu = G.of.obj) (v : V ⟶ B) :
    let X := (markedMapPull Y.hom (m+1) v).obj G
    ∃ d : BigJFixedStarFamily i (B := V) X,
      (∀ j (b : Fin (d.count j)) (x : V.left),
        d.right j ((d.arm j).of.obj.curve.marking b.castSucc x) ∉ Set.range d.left) ∧
      IsEmpty d.I ∧ ∀ a : Fin m,
      ∃ w : Fin d.slots, w ∉ Set.range d.slot ∧
        d.centre.of.obj.curve.marking w.castSucc ≫ d.left = X.of.obj.curve.marking a.castSucc := by
  obtain ⟨⟨g,hg⟩⟩ := G
  change P.of.obj.postcomp u hu = g at he
  subst g
  let G : MarkedMapObject Y.hom B.hom (m+1) := ⟨⟨P.of.obj.postcomp u hu,hg⟩⟩
  intro X
  let M := (markedMapPull F.hom (m+1) v).obj P
  let t := pullback.map F.hom V.hom Y.hom V.hom i.left (𝟙 V.left) (𝟙 S)
    (by simp only [Category.comp_id, Over.w]) (by simp)
  have ht : t ≫ pullback.snd Y.hom V.hom = pullback.snd F.hom V.hom := by simp [t]
  have ti : t ≫ pullback.fst Y.hom V.hom = pullback.fst F.hom V.hom ≫ i.left := by simp [t]
  refine bigJFixed_star_centre i X M
    (HilbertGraph.markedMapPull_isStableMap F.hom _ v P st) t ht ti ?_
  have eq : M.of.obj.map ≫ t = X.of.obj.map := by
    apply pullback.hom_ext
    · rw [Category.assoc,ti,← Category.assoc]
      change (((markedMapPull F.hom _ v).obj P).of.obj.map ≫ _) ≫ _ = ((markedMapPull Y.hom _ v).obj G).of.obj.map ≫ _
      rw [HilbertGraph.markedMapPull_map_fst F.hom _ v P,
        HilbertGraph.markedMapPull_map_fst Y.hom _ v G]
      change _ = pullback.fst P.of.obj.curve.toBase v.left ≫ (P.of.obj.map ≫ u) ≫ _
      rw [Category.assoc,Category.assoc,Category.assoc,hi]
    · rw [Category.assoc,ht,M.of.obj.w,X.of.obj.w]
      rfl
  have hw := (M.of.obj.postcomp t ht).w
  change (⟨X.of.obj.curve,M.of.obj.map ≫ t,hw⟩ :
    PrestableMap (pullback.snd Y.hom V.hom) (m+1)) = X.of.obj
  suffices ∀ (a : X.of.obj.curve.total ⟶ pullback Y.hom V.hom) (e : a = X.of.obj.map)
      (w : a ≫ pullback.snd _ _ = X.of.obj.curve.toBase),
      (⟨X.of.obj.curve,a,w⟩ : PrestableMap (pullback.snd Y.hom V.hom) (m+1)) = X.of.obj from
    this _ eq hw
  intro a e w
  subst a
  rfl
end HodgeAtoms
