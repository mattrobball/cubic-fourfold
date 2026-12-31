module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_labelled
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.connected_shrink
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.singular_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.local_labels
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_neighbourhood
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Smooth
import TauCeti.AlgebraicGeometry.Noetherian

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry (ConnectedAlongSection)
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Smooth locally around any geometric point, a genus zero prestable
family with a singular section is the bicartesian gluing of two genus
zero families at smooth sections. -/
theorem bigJFixed_smooth_cut {A K : Type} [CommRing A] [IsNoetherianRing A] [Field K] [IsAlgClosed K]
    {C : Scheme.{0}} [C.Over (Spec (.of A))] [PrestableFamily (C ↘ Spec (.of A))]
    (hg : Stack.GenusZero (C ↘ Spec (.of A)))
    (s : Spec (.of A) ⟶ (C.singularLocus A).subscheme)
    (hs : s ≫ (C.singularLocus A).subschemeι ≫ (C ↘ Spec (.of A)) = 𝟙 _)
    (a : Spec (.of K) ⟶ Spec (.of A)) :
    ∃ (L : Type) (_ : CommRing L) (_ : IsNoetherianRing L) (_ : ConnectedSpace (Spec (.of L)))
      (b : Spec (.of L) ⟶ Spec (.of A)) (z : Spec (.of K) ⟶ Spec (.of L)),
      Smooth b ∧ z ≫ b = a ∧
      ∃ (Y : Scheme.{0}) (p : Y ⟶ C) (q : Y ⟶ Spec (.of L))
        (t : Spec (.of L) ⟶ Y) (U : Fin 2 → Y.Opens),
        IsPullback p q (C ↘ Spec (.of A)) b ∧
        t ≫ p = b ≫ s ≫ (C.singularLocus A).subschemeι ∧ t ≫ q = 𝟙 _ ∧
        (∀ w, QuasiCompact (U w).ι) ∧ Disjoint (U 0 : Set Y) (U 1) ∧
        (U 0 : Set Y) ∪ U 1 = (Set.range t)ᶜ ∧
        let X := fun w => (U w).ι.ker.subscheme
        let i := fun w => (U w).ι.ker.subschemeι
        ∃ l : ∀ w, Spec (.of L) ⟶ X w, (∀ w, l w ≫ i w = t) ∧
          IsPullback (l 0) (l 1) (i 0) (i 1) ∧ IsPushout (l 0) (l 1) (i 0) (i 1) ∧
          ∀ w, ∃ _ : PrestableFamily (i w ≫ q), Stack.GenusZero (i w ≫ q) ∧
            Set.range (l w) ⊆ (i w ≫ q).smoothLocus ∧
            (∃ e : (U w).toScheme ⟶ X w, IsOpenImmersion e ∧ e ≫ i w = (U w).ι ∧
              Set.range e = (Set.range (l w))ᶜ) ∧
            ∀ {T : Scheme.{0}} (g : T ⟶ Spec (.of L)),
              (pullback.fst (pullback.fst q g) (U w).ι).ker = (i w).ker.comap (pullback.fst q g) := by
  let π := (C ↘ Spec (.of A))
  let σ := s ≫ (C.singularLocus A).subschemeι
  have sec : σ ≫ π = 𝟙 _ := (Category.assoc _ _ _).trans hs
  have sing (y) : σ y ∉ π.smoothLocus := by
    apply (C.mem_support_singularLocus_iff_notMem_smoothLocus (R := A) _).mp
    change σ y ∈ ((C.singularLocus A).support : Set C)
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨s y,rfl⟩
  have : IsClosedImmersion σ := σ.isClosedImmersion_of_comp_eq_id sec
  let W : C.Opens := ⟨(Set.range σ)ᶜ,σ.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let j := W.ι
  have : IsNoetherian C := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType π
  have : QuasiCompact j := by unfold j; infer_instance
  obtain ⟨R,_,b,y,hb,hy,r,hr,lab⟩ :=
    bigJFixed_local_labels π hg σ sec sing j W.range_ι a
  obtain ⟨Y,_,_,p,t,k,pb,tp,tq,st,ok,qk,ran,ke,hfp,red⟩ :=
    bigJFixed_singular_pullback s hs j W.range_ι b
  let q := (Y ↘ Spec (.of R))
  let τ := t ≫ (Y.singularLocus R).subschemeι
  have hg' := Stack.GenusZero.of_isPullback pb hg
  have args : ∃ h : ∀ i, r i ≫ k ≫ q = 𝟙 _, Function.Surjective
      (β := _root_.ConnectedComponents ((k ≫ q).fiber (y (IsLocalRing.closedPoint K)))) fun i =>
      ((ConnectedAlongSection.mk _ _ (k ≫ q) (r i) (h i)).sectionPoint (y (IsLocalRing.closedPoint K)) :
        _root_.ConnectedComponents ((k ≫ q).fiber (y (IsLocalRing.closedPoint K)))) := by
    change k ≫ q = _ at ke
    rw [ke]
    exact ⟨hr,lab⟩
  obtain ⟨h,cover⟩ := args
  obtain ⟨V,hV,labels⟩ := bigJFixed_label_neighbourhood q hg' τ tq st k ran hfp r h _ cover
  obtain ⟨L,_,noeth,alg,conn,z,zy,op,sub⟩ := bigJFixed_connected_shrink b y V hV
  let u := Spec.algebraMap R L
  obtain ⟨v,U,vp,vq,qu,dis,cov,_,cut⟩ :=
    bigJFixed_cut_labelled (R := L) hg' t ((Category.assoc _ _ _).symm.trans tq) k ran r h
      (fun w => labels _ (sub (Set.mem_range_self w)))
  have pu := (IsPullback.of_hasPullback u q).flip.paste_horiz pb
  refine ⟨L,_,noeth,conn,u ≫ b,z,by infer_instance,?_,_,_,_,v,U,pu,?_,vq,qu,dis,cov,cut⟩
  · rw [← Category.assoc,zy,hy]
  · rw [← Category.assoc,vp,Category.assoc,tp,Category.assoc]

end HodgeAtoms
