module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_standard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_genus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_prestable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_neighbourhood

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.NodeAlgebra
namespace HodgeAtoms

/-- The closed piece of a labelled cut is prestable of genus zero, and its
attaching section lies in the smooth locus. -/
theorem bigJFixed_cut_piece {X Y C S : Scheme.{0}} (π : C ⟶ S) [PrestableFamily π]
    (hg : Stack.GenusZero π) {i : X ⟶ C} [IsClosedImmersion i] {j : Y ⟶ C}
    {s : S ⟶ X} {t : S ⟶ Y} (h : IsPushout s t i j) (hs : s ≫ i ≫ π = 𝟙 S)
    (U V : C.Opens) [QuasiCompact U.ι] (hi : i.ker = U.ι.ker)
    (hd : Disjoint (U : Set C) V) (hc : (U : Set C) ∪ V = (Set.range (s ≫ i))ᶜ)
    (charts : ∀ y : S, ∃ (R : Type) (_ : CommRing R) (a : Spec (.of R) ⟶ S)
      (B : Scheme.{0}) (f : B ⟶ C) (g : B ⟶ Spec (.of (TauCeti.NodeAlgebra R 0))) (w : Fin 2),
      Etale a ∧ Etale f ∧ Etale g ∧ i (s y) ∈ Set.range f ∧
      f ≫ π = g ≫ Spec.algebraMap R (TauCeti.NodeAlgebra R 0) ≫ a ∧
      f ⁻¹' Set.range U.ι = g ⁻¹' Set.range (Spec.map (CommRingCat.ofHom
        (algebraMap (TauCeti.NodeAlgebra R 0) (Localization.Away (coord (0 : R) w)))))) :
    ∃ _ : PrestableFamily (i ≫ π), Stack.GenusZero (i ≫ π) ∧
      Set.range s ⊆ (i ≫ π).smoothLocus ∧
      ∃ e : U.toScheme ⟶ X, IsOpenImmersion e ∧ e ≫ i = U.ι ∧ Set.range e = (Set.range s)ᶜ := by
  have near (y : S) : ∃ (W : Scheme.{0}) (k : W ⟶ X), Etale k ∧
      s y ∈ Set.range k ∧ SmoothOfRelativeDimension 1 (k ≫ i ≫ π) := by
    obtain ⟨R,_,a,B,f,g,w,_,_,_,hx,hbase,hopen⟩ := charts y
    obtain ⟨l,_,hl,_⟩ := bigJFixed_cut_standard R a w
    exact bigJFixed_cut_neighbourhood π _ i l U hi _ hl f g hbase hopen _ hx
  have hp := bigJFixed_cut_prestable π h hs U V hi hd hc near
  refine ⟨hp,bigJFixed_cut_genus π hg i,?_,bigJFixed_cut_off_node i s U V hi hd hc⟩
  rintro _ ⟨y,rfl⟩
  obtain ⟨W,k,_,hy,_⟩ := near y
  have := SmoothOfRelativeDimension.smooth 1 (k ≫ i ≫ π)
  exact bigJFixed_cut_smooth k (i ≫ π) hy

/-- Restrict the original map to a prestable cut piece. Keep the selected
original markings in order and append the attaching section as the last mark. -/
theorem bigJFixed_cut_markings {X S T : Scheme.{0}} {q : T ⟶ S} {n m : ℕ}
    (A : PrestableMap q n) (i : X ⟶ A.curve.total) [IsClosedImmersion i]
    [PrestableFamily (i ≫ A.curve.toBase)] (s : S ⟶ X) (hs : s ≫ i ≫ A.curve.toBase = 𝟙 S)
    (sm : Set.range s ⊆ (i ≫ A.curve.toBase).smoothLocus) (U : A.curve.total.Opens)
    (e : U.toScheme ⟶ X) [IsOpenImmersion e] (he : e ≫ i = U.ι) (hc : Set.range e = (Set.range s)ᶜ)
    (u : Fin m ↪ Fin n) (hu : ∀ a, Set.range (A.curve.marking (u a)) ⊆ U) :
    ∃ (P : PrestableMap q (m+1)) (b : P.curve.total ≅ X),
      b.hom ≫ i ≫ A.map = P.map ∧ b.hom ≫ i ≫ A.curve.toBase = P.curve.toBase ∧
      P.curve.marking (Fin.last m) ≫ b.hom = s ∧
      (∀ a : Fin m, P.curve.marking a.castSucc ≫ b.hom ≫ i = A.curve.marking (u a)) ∧
      P.ev (Fin.last m) = s ≫ i ≫ A.map ∧ (∀ a : Fin m, P.ev a.castSucc = A.ev (u a)) := by
  let l (a : Fin m) := IsOpenImmersion.lift U.ι (A.curve.marking (u a))
    (by rw [U.range_ι]; exact hu a)
  let r : Fin (m+1) → (S ⟶ X) := Fin.snoc (fun a => l a ≫ e) s
  have last : r (Fin.last m) = s := Fin.snoc_last ..
  have old (a : Fin m) : r a.castSucc = l a ≫ e := Fin.snoc_castSucc ..
  have eq (a : Fin m) : r a.castSucc ≫ i = A.curve.marking (u a) := by
    rw [old,Category.assoc,he]; exact IsOpenImmersion.lift_fac ..
  have sec (a) : r a ≫ i ≫ A.curve.toBase = 𝟙 S := by
    cases a using Fin.lastCases with
    | last => rw [last,hs]
    | cast b => rw [← Category.assoc,eq,A.curve.marking_comp_toBase]
  have sep (a : Fin m) : Disjoint (Set.range (r a.castSucc)) (Set.range (r (Fin.last m))) := by
    rw [old,last]
    apply Set.disjoint_left.mpr
    rintro _ ⟨y,rfl⟩ h
    exact (show (l a ≫ e) y ∈ (Set.range s)ᶜ by rw [← hc]; exact ⟨l a y,rfl⟩) h
  have dis : Pairwise (fun a b => Disjoint (Set.range (r a)) (Set.range (r b))) := by
    intro a b h
    cases a using Fin.lastCases <;> cases b using Fin.lastCases
    · exact (h rfl).elim
    · exact (sep _).symm
    · exact sep _
    · rename_i a b
      apply Set.disjoint_left.mpr
      rintro _ ⟨y,rfl⟩ ⟨z,hz⟩
      apply Set.disjoint_left.mp (A.curve.pairwise_disjoint_range
        (show u a ≠ u b from fun k => h (congrArg Fin.castSucc (u.injective k))))
      · exact ⟨y,rfl⟩
      · exact ⟨z,by rw [← eq,← eq,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hz]⟩
  have smooth (a) : Set.range (r a) ⊆ (i ≫ A.curve.toBase).smoothLocus := by
    cases a using Fin.lastCases with
    | last => rw [last]; exact sm
    | cast b =>
      rintro _ ⟨y,rfl⟩
      rw [old,Scheme.Hom.comp_apply]
      change l b y ∈ e ⁻¹ᵁ (i ≫ A.curve.toBase).smoothLocus
      rw [Scheme.Hom.preimage_smoothLocus_eq]
      have heq : e ≫ i ≫ A.curve.toBase = U.ι ≫ A.curve.toBase := by rw [← Category.assoc,he]
      have eqL (p q : U.toScheme ⟶ S) [LocallyOfFinitePresentation p] [LocallyOfFinitePresentation q]
          (h : p = q) : p.smoothLocus = q.smoothLocus := by subst q; rfl
      rw [eqL _ _ heq,← Scheme.Hom.preimage_smoothLocus_eq]
      change U.ι (l b y) ∈ A.curve.toBase.smoothLocus
      rw [← Scheme.Hom.comp_apply,IsOpenImmersion.lift_fac]
      exact A.curve.range_marking_subset_smoothLocus _ (Set.mem_range_self y)
  let P : PrestableMap q (m+1) :=
    ⟨⟨X,i ≫ A.curve.toBase,r,sec,dis,smooth⟩,i ≫ A.map,by rw [Category.assoc,A.w]⟩
  refine ⟨P,Iso.refl _,Category.id_comp _,Category.id_comp _,?_,?_,?_,?_⟩
  · exact (Category.comp_id _).trans last
  · intro a; exact (congrArg (r a.castSucc ≫ ·) (Category.id_comp i)).trans (eq a)
  · rw [← PrestableMap.marking_comp_map]; exact congrArg (· ≫ i ≫ A.map) last
  · intro a; rw [← PrestableMap.marking_comp_map,← PrestableMap.marking_comp_map]; exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.map) (eq a))

end HodgeAtoms
