module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.quasiCompact_dominant_hits_genericPoint

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Quasi-compact complement avoidance, Stacks Project, Lemma 29.8.6 (Tag 02NE), as used to pass
from part (3) to part (4) of Lemma 29.52.1 (Tag 02NW). A quasi-compact restriction whose source
meets the generic point only inside `W` misses the complement of `W` over some smaller open. -/
@[blueprint "exists_open_avoiding_quasiCompact_complement"]
theorem exists_open_avoiding_quasiCompact_complement
    {X U : Scheme.{u}} [IsIntegral U] (f : X ⟶ U)
    {T : U.Opens} (hT : (genericPoint U : U) ∈ T)
    (hqc : QuasiCompact (f ∣_ T))
    (W : X.Opens)
    (hW : ∀ x : X, f.base x = genericPoint U → x ∈ W) :
    ∃ V : U.Opens, V ≤ T ∧ (genericPoint U : U) ∈ V ∧ f ⁻¹ᵁ V ≤ W := by
  let η : U := genericPoint U
  let ηT : T.toScheme := ⟨η, hT⟩
  let XT := (f ⁻¹ᵁ T).toScheme
  let fT : XT ⟶ T := f ∣_ T
  let WT : XT.Opens :=
    TopologicalSpace.Opens.comap ⟨(f ⁻¹ᵁ T).ι.base, (f ⁻¹ᵁ T).ι.continuous⟩ W
  let I := Scheme.IdealSheafData.vanishingIdeal WT.compl
  let C := I.subscheme
  let i := I.subschemeι
  let g : C ⟶ T := i ≫ fT
  letI : QuasiCompact fT := hqc
  have hg : QuasiCompact g := by
    infer_instance
  have hFiberAvoidsRange : ηT ∉ Set.range (g.base) := by
    rintro ⟨z, hz⟩
    have hzT : fT.base (i.base z) = ηT := by
      change fT (i z) = ηT at hz
      exact hz
    have hx : f ((f ⁻¹ᵁ T).ι (i z)) = η := by
      have hval := congrArg (fun y : T => (y : U)) hzT
      change ((f ∣_ T) (i z)).val = η at hval
      have hι := Scheme.Opens.ι_apply (f ⁻¹ᵁ T) (i z)
      rw [hι]
      simpa only [morphismRestrict_base_coe] using hval
    have hxnot : ((f ⁻¹ᵁ T).ι (i z)) ∉ W := by
      have hnot : i.base z ∉ WT :=
        (Scheme.IdealSheafData.mem_range_subschemeι_vanishingIdeal_compl_iff
          WT (i.base z)).mp ⟨z, rfl⟩
      simpa [WT, TopologicalSpace.Opens.mem_comap] using hnot
    exact hxnot (hW _ hx)
  have hShrink : ∃ V : U.Opens, V ≤ T ∧ η ∈ V ∧ f ⁻¹ᵁ V ≤ W := by
    letI : Nonempty T.toScheme := ⟨ηT⟩
    letI : IrreducibleSpace T.toScheme := T.ι.isOpenEmbedding.irreducibleSpace
    letI : IsDominant T.ι := inferInstance
    have hGenericEq : genericPoint T.toScheme = ηT := by
      apply T.ι.isOpenEmbedding.injective
      calc
        T.ι (genericPoint T.toScheme) = genericPoint U :=
          Scheme.Hom.genericPoint_eq_of_isDominant T.ι
        _ = T.ι ηT := by simpa [η, ηT, Scheme.Opens.ι_apply]
    have hηNotImage : genericPoint T.toScheme ∉ Set.range g.imageι := by
      intro hηImage
      have hsingleton :
          ({genericPoint T.toScheme} : Set T.toScheme) ⊆ Set.range g.imageι := by
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        exact hηImage
      have hclosed : IsClosed (Set.range g.imageι) :=
        g.imageι.isClosedEmbedding.isClosed_range
      have hclosure :
          closure ({genericPoint T.toScheme} : Set T.toScheme) ⊆ Set.range g.imageι :=
        closure_minimal hsingleton hclosed
      have hsurjRange : Set.range g.imageι = Set.univ := by
        ext y
        constructor
        · intro _
          trivial
        · intro _
          have hy : y ∈ closure ({genericPoint T.toScheme} : Set T.toScheme) := by
            rw [genericPoint_closure]
            trivial
          exact hclosure hy
      letI : QuasiCompact g := hg
      letI : Function.Surjective g.imageι := Set.range_eq_univ.mp hsurjRange
      have hImageDense : DenseRange g.imageι :=
        (Set.range_eq_univ.mp hsurjRange).denseRange
      have hToImageDominant : IsDominant g.toImage := by infer_instance
      have hToImageDense : DenseRange g.toImage := hToImageDominant.denseRange
      have hDenseComp : DenseRange (g.toImage ≫ g.imageι) :=
        hImageDense.comp hToImageDense g.imageι.continuous
      have hDense : DenseRange g := by
        rw [← g.toImage_imageι]
        exact hDenseComp
      letI : IsDominant g := by
        exact ⟨hDense⟩
      obtain ⟨z, hz⟩ := quasiCompact_dominant_hits_genericPoint (f := g)
      apply hFiberAvoidsRange
      exact ⟨z, hz.trans hGenericEq⟩
    let VT : T.toScheme.Opens :=
      ⟨(Set.range g.imageι)ᶜ, g.imageι.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    have hηVT : (genericPoint T.toScheme : T.toScheme) ∈ VT := by
      simpa [VT] using hηNotImage
    let V : U.Opens := T.ι ''ᵁ VT
    have hVη : η ∈ V := by
      have hηmap : T.ι ηT = η := by
        calc
          T.ι ηT = T.ι (genericPoint T.toScheme) := congrArg T.ι hGenericEq.symm
          _ = genericPoint U := Scheme.Hom.genericPoint_eq_of_isDominant T.ι
          _ = η := rfl
      have hmem : T.ι ηT ∈ V :=
        (Scheme.Opens.mem_ι_image_iff (x := ηT) (V := VT)).mpr (by
          rw [← hGenericEq]
          exact hηVT)
      simpa [hηmap] using hmem
    have hVle : V ≤ T := T.ι_image_le VT
    have hpre : f ⁻¹ᵁ V ≤ W := by
      intro x hx
      have hfxV : f x ∈ V := by simpa using hx
      have hfxT : f x ∈ T := hVle hfxV
      let xT : XT := ⟨x, hfxT⟩
      have hpoint : T.ι (fT xT) = f x := by
        calc
          T.ι (fT xT) = (fT xT).val := Scheme.Opens.ι_apply T (fT xT)
          _ = f ((f ⁻¹ᵁ T).ι xT) := by
            rw [morphismRestrict_base_coe]
            rfl
          _ = f x := by
            simpa [xT, Scheme.Opens.ι_apply]
      have hfxImage : T.ι (fT xT) ∈ V := hpoint ▸ hfxV
      have hfxVT : fT xT ∈ VT :=
        (Scheme.Opens.mem_ι_image_iff (x := fT xT) (V := VT)).mp hfxImage
      by_contra hxW
      have hxTnot : xT ∉ WT := by
        intro hmem
        apply hxW
        have hmem' : (f ⁻¹ᵁ T).ι.base xT ∈ W := by
          change xT ∈ TopologicalSpace.Opens.comap
            ⟨(f ⁻¹ᵁ T).ι.base, (f ⁻¹ᵁ T).ι.continuous⟩ W at hmem
          exact (TopologicalSpace.Opens.mem_comap).mp hmem
        simpa [xT, Scheme.Opens.ι_apply] using hmem'
      have hxRange : xT ∈ Set.range i :=
        (Scheme.IdealSheafData.mem_range_subschemeι_vanishingIdeal_compl_iff
          WT xT).mpr hxTnot
      obtain ⟨c, hc⟩ := hxRange
      have hgc : g c ∈ VT := by
        simpa [g, hc] using hfxVT
      have hgcRange : g c ∈ Set.range g.imageι := by
        refine ⟨g.toImage c, ?_⟩
        change (g.toImage ≫ g.imageι) c = g c
        exact congrArg (fun k : C ⟶ T.toScheme => k c) (Scheme.Hom.toImage_imageι g)
      have hgcNotRange : g c ∉ Set.range g.imageι := by
        simpa [VT] using hgc
      exact hgcNotRange hgcRange
    exact ⟨V, hVle, by simpa [η] using hVη, hpre⟩
  exact hShrink

end HodgeAtoms.Stack
