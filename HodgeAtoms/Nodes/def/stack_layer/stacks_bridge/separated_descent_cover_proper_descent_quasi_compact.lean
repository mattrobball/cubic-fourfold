module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_field_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import Mathlib.AlgebraicGeometry.Pullbacks

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Quasi-compactness of a morphism onto a representable presheaf descends along an étale
surjective base change: for an affine test scheme, finitely many affine opens of the base-change
scheme already cover it, the points spaces over those affines are compact by hypothesis, and
every point of the original points space comes, after a field extension, from one of them. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.proper_descent.quasi_compact"]
theorem isQuasiCompactHom_of_pullback_snd_etale_surjective {F : SchemePresheaf.{u}}
    {T T' : Scheme.{u}} {q : F ⟶ yoneda.obj T} (e : T' ⟶ T) (he : Etale e) (hes : Surjective e)
    (h : IsQuasiCompactHom (pullback.snd q (yoneda.map e))) : IsQuasiCompactHom q := by
  haveI := he
  haveI := hes
  intro V hV s
  haveI := hV
  set 𝒰 := (pullback s e).affineCover with h𝒰def
  set Uimg : 𝒰.I₀ → Set V := fun i => Set.range ⇑(𝒰.f i ≫ pullback.fst s e) with hUdef
  have hopen : ∀ i, IsOpen (Uimg i) := by
    intro i
    apply IsOpenMap.isOpen_range
    exact (pullback.fst s e).isOpenMap.comp ((𝒰.f i).isOpenEmbedding.isOpenMap)
  have hcover : ⋃ i, Uimg i = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨w', hw'⟩ := (inferInstance : Surjective (pullback.fst s e)).surj p
    obtain ⟨w0, hw0⟩ := 𝒰.covers w'
    refine Set.mem_iUnion.mpr ⟨𝒰.idx w', w0, ?_⟩
    rw [Scheme.Hom.comp_apply, hw0, hw']
  obtain ⟨ι, hι⟩ := isCompact_univ.elim_finite_subcover Uimg hopen (by simp [hcover])
  -- The comparison maps from the pulled-back points spaces over the affines of the cover.
  set μ : ∀ i : 𝒰.I₀, pullback (pullback.snd q (yoneda.map e))
        (yoneda.map (𝒰.f i ≫ pullback.snd s e)) ⟶ pullback q (yoneda.map s) := fun i =>
    pullback.map _ _ q (yoneda.map s) (pullback.fst q (yoneda.map e))
      (yoneda.map (𝒰.f i ≫ pullback.fst s e)) (yoneda.map e)
      (by simp [pullback.condition])
      (by
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        rw [Category.assoc, Category.assoc, pullback.condition]) with hμdef
  have hμsnd : ∀ i : 𝒰.I₀, μ i ≫ pullback.snd q (yoneda.map s) =
      pullback.snd (pullback.snd q (yoneda.map e)) (yoneda.map (𝒰.f i ≫ pullback.snd s e)) ≫
        yoneda.map (𝒰.f i ≫ pullback.fst s e) := by
    intro i
    simp [hμdef, pullback.map]
  -- Every point of the pulled-back points space comes from one of the finitely many affines.
  have hsurj : ∀ p : Points (pullback q (yoneda.map s)),
      ∃ i ∈ ι, ∃ y : Points (pullback (pullback.snd q (yoneda.map e))
        (yoneda.map (𝒰.f i ≫ pullback.snd s e))), Points.map (μ i) y = p := by
    intro p
    obtain ⟨a, rfl⟩ := Points.exists_rep p
    obtain ⟨ptS⟩ : Nonempty a.S := (isSpecOfField_subsingleton a.isSpecOfField).2
    set xF : F.obj (op a.S) := (pullback.fst q (yoneda.map s)).app (op a.S) a.x with hxFdef
    set v : a.S ⟶ V := (pullback.snd q (yoneda.map s)).app (op a.S) a.x with hvdef
    have ha2 : q.app (op a.S) xF = (yoneda.map s).app (op a.S) v := by
      have h := congrArg (fun φ : pullback q (yoneda.map s) ⟶ yoneda.obj T =>
        φ.app (op a.S) a.x) (pullback.condition (f := q) (g := yoneda.map s))
      simpa [hxFdef, hvdef] using h
    have hptV : v ptS ∈ ⋃ i ∈ ι, Uimg i := hι (Set.mem_univ _)
    simp only [Set.mem_iUnion] at hptV
    obtain ⟨i, hiι, w0, hw0⟩ := hptV
    obtain ⟨L, hL, iL, wL, hwL⟩ :=
      exists_fieldPoint_lift a.isSpecOfField v w0 ⟨ptS, hw0⟩
    have hxcond : (yoneda.map iL ≫ yonedaEquiv.symm xF) ≫ q =
        yoneda.map (wL ≫ 𝒰.f i ≫ pullback.snd s e) ≫ yoneda.map e := by
      apply yonedaEquiv.injective
      simp only [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
      calc q.app (op L) (F.map iL.op xF)
          = (yoneda.obj T).map iL.op (q.app (op a.S) xF) :=
            NatTrans.naturality_apply q iL.op xF
        _ = (yoneda.obj T).map iL.op ((yoneda.map s).app (op a.S) v) := by rw [ha2]
        _ = (yoneda.map s).app (op L) (iL ≫ v) := by
            simp [hvdef, NatTrans.naturality_apply]
        _ = (wL ≫ 𝒰.f i ≫ pullback.snd s e) ≫ e := by
            rw [← hwL]
            simp [Category.assoc, pullback.condition]
    set xL : yoneda.obj L ⟶ pullback q (yoneda.map e) :=
      pullback.lift (yoneda.map iL ≫ yonedaEquiv.symm xF)
        (yoneda.map (wL ≫ 𝒰.f i ≫ pullback.snd s e)) hxcond with hxLdef
    set yx : yoneda.obj L ⟶ pullback (pullback.snd q (yoneda.map e))
        (yoneda.map (𝒰.f i ≫ pullback.snd s e)) :=
      pullback.lift xL (yoneda.map wL) (by
        apply yonedaEquiv.injective
        simp only [yonedaEquiv_comp, yonedaEquiv_yoneda_map, hxLdef, pullback.lift_snd]
        simp [Category.assoc]) with hyxdef
    refine ⟨i, hiι, Points.mk ⟨L, hL, yonedaEquiv yx⟩, ?_⟩
    rw [Points.map_mk]
    apply points_mk_eq_iff.mpr
    refine ⟨L, hL, 𝟙 L, iL, ?_⟩
    apply yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · calc (yonedaEquiv.symm ((pullback q (yoneda.map s)).map (𝟙 L).op
              ((μ i).app (op L) (yonedaEquiv yx)))) ≫ pullback.fst q (yoneda.map s)
          = yx ≫ μ i ≫ pullback.fst q (yoneda.map s) := by
            rw [yonedaEquiv_symm_map, ← yonedaEquiv_comp, Equiv.symm_apply_apply]
            simp
        _ = yoneda.map iL ≫ yonedaEquiv.symm xF := by
            simp [hyxdef, hxLdef, hμdef, pullback.map, Category.assoc]
        _ = (yonedaEquiv.symm ((pullback q (yoneda.map s)).map iL.op a.x)) ≫
              pullback.fst q (yoneda.map s) := by
            simp only [yonedaEquiv_symm_map, yonedaEquiv_symm_naturality_right, Category.assoc,
              NatTrans.naturality_apply, ← hxFdef]
            exact (yonedaEquiv_symm_map iL.op xF).symm
    · calc (yonedaEquiv.symm ((pullback q (yoneda.map s)).map (𝟙 L).op
              ((μ i).app (op L) (yonedaEquiv yx)))) ≫ pullback.snd q (yoneda.map s)
          = yx ≫ μ i ≫ pullback.snd q (yoneda.map s) := by
            rw [yonedaEquiv_symm_map, ← yonedaEquiv_comp, Equiv.symm_apply_apply]
            simp
        _ = yoneda.map (wL ≫ 𝒰.f i ≫ pullback.fst s e) := by
            simp [hyxdef, hμdef, pullback.map, Category.assoc]
        _ = yoneda.map iL ≫ yonedaEquiv.symm v := by
            calc yoneda.map (wL ≫ 𝒰.f i ≫ pullback.fst s e)
                = yoneda.map iL ≫ yoneda.map v := by rw [hwL, Functor.map_comp]
              _ = yoneda.map iL ≫ yonedaEquiv.symm v :=
                  congrArg _ ((yonedaEquiv.eq_symm_apply).mpr (yonedaEquiv_yoneda_map v))
        _ = (yonedaEquiv.symm ((pullback q (yoneda.map s)).map iL.op a.x)) ≫
              pullback.snd q (yoneda.map s) := by
            simp only [yonedaEquiv_symm_map, yonedaEquiv_symm_naturality_right, Category.assoc,
              NatTrans.naturality_apply, ← hvdef]
            exact (yonedaEquiv_symm_map (F := yoneda.obj V) iL.op v).symm
  refine ⟨?_⟩
  rw [isCompact_iff_finite_subcover]
  intro ιU U hUo hcoverU
  have hchoice : ∀ i ∈ ι, ∃ t : Finset ιU, Set.univ ⊆
      ⋃ j ∈ t, (Points.map (μ i)) ⁻¹' U j := by
    intro i _
    have hcomp : CompactSpace (Points (pullback (pullback.snd q (yoneda.map e))
        (yoneda.map (𝒰.f i ≫ pullback.snd s e)))) :=
      h _ (by infer_instance) _
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun j => (Points.map (μ i)) ⁻¹' U j)
      (fun j => (pointsMap_continuous _).isOpen_preimage _ (hUo j))
      (by
        intro y _
        have hy2 := hcoverU (Set.mem_univ (Points.map (μ i) y))
        simpa using hy2)
    exact ⟨t, ht⟩
  choose t ht using hchoice
  classical
  refine ⟨ι.biUnion (fun i => if h : i ∈ ι then t i h else ∅), ?_⟩
  intro p _
  obtain ⟨i, hiι, y, hy⟩ := hsurj p
  have hyU : y ∈ ⋃ j ∈ t i hiι, (Points.map (μ i)) ⁻¹' U j :=
    ht i hiι (Set.mem_univ y)
  simp only [Set.mem_iUnion] at hyU
  obtain ⟨j, hjt, hjy⟩ := hyU
  have hjy' : Points.map (μ i) y ∈ U j := hjy
  rw [hy] at hjy'
  refine Set.mem_biUnion ?_ hjy'
  rw [Finset.mem_coe, Finset.mem_biUnion]
  refine ⟨i, hiι, ?_⟩
  simp only [dif_pos hiι]
  exact hjt

end HodgeAtoms.Stack
