module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.smoothing_target.fibre_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open.api.coe
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus.api.mem_iff
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_eq_of_iso
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack AlgebraicTopology.Singular
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

/-- On arbitrary test schemes the centre retains stability under the
fixed inclusion and has the pushed-forward integral homology class. -/
theorem bigJFixed_inclusion_degree (F Y : SmoothProjectiveComplexVariety)
    (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint F.over)) (B : Over S)
    (M : MarkedMapObject F.structureMap B.hom n)
    (h : (degreeStableMapProperty F n β).prop ⟨op B⟩ M) :
    let t := pullback.map F.structureMap B.hom Y.structureMap B.hom i.left (𝟙 B.left) (𝟙 S)
      (by rw [Category.comp_id]; exact (Over.w i).symm) (by simp)
    let ht : t ≫ pullback.snd Y.structureMap B.hom = pullback.snd F.structureMap B.hom := by simp [t]
    (degreeStableMapProperty Y n
      (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map i) β)).prop ⟨op B⟩
      ⟨⟨M.of.obj.postcomp t ht,M.of.property⟩⟩ := by
  intro t ht
  let u := fun (T : Over S) => pullback.map F.structureMap T.hom Y.structureMap T.hom
    i.left (𝟙 T.left) (𝟙 S) (by rw [Category.comp_id]; exact (Over.w i).symm) (by simp)
  have hu (T) : u T ≫ pullback.snd Y.structureMap T.hom =
      pullback.snd F.structureMap T.hom := by simp [u]
  have hi (T) : u T ≫ pullback.fst Y.structureMap T.hom =
      pullback.fst F.structureMap T.hom ≫ i.left := by simp [u]
  let post (T : Over S) (P : MarkedMapObject F.structureMap T.hom n) :
      MarkedMapObject Y.structureMap T.hom n := ⟨⟨P.of.obj.postcomp (u T) (hu T),P.of.property⟩⟩
  let γ := IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map i) β
  apply degreeStableMapProperty_intro
  swap
  · apply stableMapObjectProperty_prop_iff.mpr
    have sq : IsPullback t (pullback.fst F.structureMap B.hom) (pullback.fst Y.structureMap B.hom) i.left := by
      refine IsPullback.of_right ?_ (hi B) (IsPullback.of_hasPullback Y.structureMap B.hom).flip
      rw [ht, show i.left ≫ Y.structureMap = F.structureMap from Over.w i]
      exact (IsPullback.of_hasPullback _ _).flip
    have : IsClosedImmersion t :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion) sq.flip
        inferInstance
    exact (M.of.obj.isStableMap_postcomp_iff_of_locallyQuasiFinite t ht).mpr
      (stableMapObjectProperty_prop_iff.mp (degreeStableMapProperty_stable h))
  have nat (T V : Over S) (v : V ⟶ T) (P : MarkedMapObject F.structureMap T.hom n) :
      Nonempty (post V ((markedMapPull F.structureMap n v).obj P) ≅
        (markedMapPull Y.structureMap n v).obj (post T P)) := by
    as_aux_lemma =>
    let A := (markedMapPull F.structureMap n v).obj P
    let G := (markedMapPull Y.structureMap n v).obj (post T P)
    have eq : A.of.obj.map ≫ u V = G.of.obj.map := by
      apply pullback.hom_ext
      · rw [Category.assoc,hi,← Category.assoc]
        rw [HilbertGraph.markedMapPull_map_fst F.structureMap _ v P,
          HilbertGraph.markedMapPull_map_fst Y.structureMap _ v (post T P)]
        change _ = pullback.fst P.of.obj.curve.toBase v.left ≫ (P.of.obj.map ≫ u T) ≫ _
        rw [Category.assoc,Category.assoc,Category.assoc,hi]
      · rw [Category.assoc,hu,A.of.obj.w,G.of.obj.w]
        rfl
    exact ⟨Core.isoMk (ObjectProperty.isoMk _ (PrestableMap.isoMk
      (Iso.refl G.of.obj.curve) ((Category.id_comp _).trans eq.symm)))⟩
  have finite (T : Over S) [LocallyOfFiniteType T.hom]
      (P : MarkedMapObject F.structureMap T.hom n) :
      finiteTypeHomologicalDegreeOpen F.scheme F.structureMap n T P β ≤
        finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n T (post T P) γ := by
    as_aux_lemma =>
    apply SetLike.coe_subset_coe.mp
    rw [coe_finiteTypeHomologicalDegreeOpen, coe_finiteTypeHomologicalDegreeOpen]
    intro x hx
    rw [mem_markedMapDegreeLocus_iff] at hx ⊢
    obtain ⟨Z,hZ,hx,deg⟩ := hx
    refine ⟨Z,hZ,hx,fun s hs => ?_⟩
    let pt := Over.mk (𝟙 S)
    obtain ⟨e⟩ := nat T pt s P
    refine (markedMapFibreDegree_eq_of_iso Y.scheme Y.structureMap n e).symm.trans ?_
    refine (markedMapFibreDegree_postcomp_hom F.structureMap Y.structureMap i.left
      (Over.w i) (u pt) (hu pt) (hi pt) n ((markedMapPull F.structureMap n s).obj P)).trans ?_
    exact congrArg (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map i)) (deg s hs)
  have hd : markedMapDescendedDegreeOpen F.structureMap n B M β = ⊤ :=
    degreeStableMapProperty_degree h
  change markedMapDescendedDegreeOpen Y.structureMap n B (post B M) γ = ⊤
  rw [eq_top_iff,← hd]
  refine iSup₂_le fun U hU => iSup_le fun m => ?_
  let V := Over.mk (U.ι ≫ B.hom)
  let a : V ⟶ B := Over.homMk U.ι rfl
  obtain ⟨em⟩ := nat m.T V m.phi m.eta
  obtain ⟨ea⟩ := nat B V a M
  let em' : post V ((markedMapPull F.structureMap n m.phi).obj m.eta) ≅
      post V ((markedMapPull F.structureMap n a).obj M) := Core.isoMk (ObjectProperty.isoMk _
    ((PrestableMap.postcompFunctor (n := n) (u V) (hu V)).mapIso
      ((ObjectProperty.ι _).mapIso m.theta.hom.iso)))
  let l : FiniteTypeModelData Y.structureMap n V
      ((markedMapPull Y.structureMap n a).obj (post B M)) :=
    ⟨m.T,m.finiteType,post m.T m.eta,m.phi,em.symm ≪≫ em' ≪≫ ea⟩
  refine le_trans ?_ (le_iSup₂_of_le U hU (le_iSup_of_le l le_rfl))
  let := m.finiteType.1
  exact Set.image_mono (Set.preimage_mono (finite m.T m.eta))
end HodgeAtoms
