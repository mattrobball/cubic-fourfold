module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Restrict
import StacksFrontier.AlgebraicGeometry.Descent.RelativeGluingOverBasis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.scheme_gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.scheme_gluing.restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.scheme_gluing.preimage

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace HodgeAtoms

/-!
# Gluing a scheme from locally isomorphic pieces over a basis of opens.
-/

/-- Let `V i` be an open cover of `W` and `g i : P i ⟶ W` separated morphisms from reduced schemes with
image in `V i`, monomorphisms over an open `U` of `W` with dense preimage of `U`. If for all `i`, `j`
the pieces `P i` and `P j` are isomorphic over `W` locally on `V i ⊓ V j`, then there is a scheme
over `W` whose restriction to every `V i` is `P i`. -/
theorem exists_glued_of_locally_iso {W : Scheme.{u}} {U : W.Opens} {ι : Type u} (V : ι → W.Opens)
    (hV : ⨆ i, V i = ⊤) (P : ι → Scheme.{u}) (g : ∀ i, P i ⟶ W) (hsep : ∀ i, IsSeparated (g i))
    (hred : ∀ i, IsReduced (P i)) (hgV : ∀ i, Set.range (g i) ⊆ V i) (hgU : ∀ i, Mono (g i ∣_ U))
    (hgd : ∀ i, Dense (g i ⁻¹ᵁ U : Set (P i)))
    (hloc : ∀ i j, ∀ x ∈ V i ⊓ V j, ∃ O : W.Opens, x ∈ O ∧
      ∃ e : (g i ⁻¹ᵁ O).toScheme ≅ (g j ⁻¹ᵁ O).toScheme, e.hom ≫ (g j ∣_ O) = g i ∣_ O) :
    ∃ (W' : Scheme.{u}) (f : W' ⟶ W), ∀ i,
      ∃ e : (f ⁻¹ᵁ V i).toScheme ≅ P i, e.hom ≫ g i = (f ⁻¹ᵁ V i).ι ≫ f := by
  classical
  set B : Set W.Opens := {O | ∃ i, O ≤ V i} with hBdef
  have hB : TopologicalSpace.Opens.IsBasis B := by
    rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
    intro U x hxU
    have hxcover : x ∈ ⨆ i, V i := by
      rw [hV]
      exact TopologicalSpace.Opens.mem_top x
    rw [TopologicalSpace.Opens.mem_iSup] at hxcover
    obtain ⟨i, hi⟩ := hxcover
    exact ⟨V i ⊓ U, ⟨i, inf_le_left⟩, ⟨hi, hxU⟩, inf_le_right⟩
  choose iOf hiOf using (fun O : B => O.2 : ∀ O : B, ∃ i, O.val ≤ V i)
  have hrange : ∀ (i : ι) (A : W.Opens), Set.range ((g i ∣_ A) ≫ A.ι) ⊆ A := by
    intro i A y hy
    obtain ⟨t, rfl⟩ := hy
    exact ((g i ∣_ A) t).2
  have hdense : ∀ (i : ι) (A : W.Opens),
      Dense (((g i ∣_ A) ≫ A.ι) ⁻¹ᵁ U : Set ((g i ⁻¹ᵁ A).toScheme)) := by
    intro i A
    have hset : ((((g i ∣_ A) ≫ A.ι) ⁻¹ᵁ U : ((g i ⁻¹ᵁ A).toScheme).Opens) :
          Set ((g i ⁻¹ᵁ A).toScheme)) =
        (((g i ∣_ A) ⁻¹ᵁ (A.ι ⁻¹ᵁ U) : ((g i ⁻¹ᵁ A).toScheme).Opens) :
          Set ((g i ⁻¹ᵁ A).toScheme)) := by
      ext t
      show ((g i ∣_ A) t).1 ∈ U ↔ ((g i ∣_ A) t).1 ∈ U
      exact Iff.rfl
    rw [hset]
    exact dense_preimage_morphismRestrict (g i) (hgd i) A
  have key : ∀ (O' O : B) (h : O'.val ≤ O.val),
      ∃ e : (g (iOf O') ⁻¹ᵁ O'.val).toScheme ≅ (g (iOf O) ⁻¹ᵁ O'.val).toScheme,
        e.hom ≫ ((g (iOf O) ∣_ O'.val) ≫ O'.val.ι) =
          (g (iOf O') ∣_ O'.val) ≫ O'.val.ι := by
    intro O' O h
    haveI := hsep (iOf O')
    haveI := hsep (iOf O)
    haveI := hred (iOf O')
    haveI := hred (iOf O)
    apply exists_iso_of_locally_iso O'.val ((g (iOf O') ∣_ O'.val) ≫ O'.val.ι)
      ((g (iOf O) ∣_ O'.val) ≫ O'.val.ι)
    · exact hrange (iOf O') O'.val
    · exact hrange (iOf O) O'.val
    · exact mono_morphismRestrict_comp_morphismRestrict_ι (g (iOf O')) (hgU (iOf O')) O'.val
    · exact mono_morphismRestrict_comp_morphismRestrict_ι (g (iOf O)) (hgU (iOf O)) O'.val
    · exact hdense (iOf O') O'.val
    · exact hdense (iOf O) O'.val
    · intro x hx
      have hxO : x ∈ O.val := h hx
      have hxVO' : x ∈ V (iOf O') ⊓ V (iOf O) := ⟨hiOf O' hx, hiOf O hxO⟩
      obtain ⟨O₁, hxO₁, e, he⟩ := hloc (iOf O') (iOf O) x hxVO'
      obtain ⟨e', he'⟩ := exists_iso_preimage_comp_morphismRestrict_of_exists_iso_preimage
        (g (iOf O')) (g (iOf O)) (hgU (iOf O')) (hgU (iOf O)) (hgd (iOf O')) (hgd (iOf O))
        O'.val O₁ e he
      exact ⟨O₁ ⊓ O'.val, ⟨hxO₁, hx⟩, e', he'⟩
  choose θ hθ using key
  have hθ' : ∀ {O' O : B} (h : O'.val ≤ O.val),
      (θ O' O h).hom ≫ (g (iOf O) ∣_ O'.val) = g (iOf O') ∣_ O'.val := by
    intro O' O h
    apply (cancel_mono O'.val.ι).mp
    rw [Category.assoc, hθ O' O h]
  have hres_proj : ∀ {O' O : B} (h : O'.val ≤ O.val),
      ((θ O' O h).hom ≫ (P (iOf O)).homOfLE ((g (iOf O)).preimage_mono h)) ≫
        (g (iOf O) ∣_ O.val) =
      (g (iOf O') ∣_ O'.val) ≫ W.homOfLE h := by
    intro O' O h
    apply (cancel_mono O.val.ι).mp
    calc (((θ O' O h).hom ≫ (P (iOf O)).homOfLE ((g (iOf O)).preimage_mono h)) ≫
          (g (iOf O) ∣_ O.val)) ≫ O.val.ι
        = (θ O' O h).hom ≫ ((g (iOf O) ∣_ O'.val) ≫ O'.val.ι) := by
          rw [Category.assoc, Category.assoc (θ O' O h).hom
            ((P (iOf O)).homOfLE ((g (iOf O)).preimage_mono h))
            ((g (iOf O) ∣_ O.val) ≫ O.val.ι),
            ← morphismRestrict_homOfLE_assoc (f := g (iOf O)) (e := h), Scheme.homOfLE_ι]
      _ = (g (iOf O') ∣_ O'.val) ≫ O'.val.ι := by
          rw [← Category.assoc, hθ' h]
      _ = ((g (iOf O') ∣_ O'.val) ≫ W.homOfLE h) ≫ O.val.ι := by
          rw [Category.assoc, Scheme.homOfLE_ι]
  have hres_proj2 : ∀ {O' O : B} (h : O'.val ≤ O.val),
      (θ O' O h).hom ≫ (P (iOf O)).homOfLE ((g (iOf O)).preimage_mono h) ≫
        (g (iOf O) ∣_ O.val) ≫ O.val.ι =
      (g (iOf O') ∣_ O'.val) ≫ O'.val.ι := by
    intro O' O h
    rw [← Category.assoc, ← Category.assoc, hres_proj h, Category.assoc, Scheme.homOfLE_ι]
  let D : Stacks.AlgebraicGeometry.Scheme.BasisGluingData W B :=
    { obj := fun O => (g (iOf O) ⁻¹ᵁ O.val).toScheme
      proj := fun O => g (iOf O) ∣_ O.val
      res := fun {O' O} h => (θ O' O h).hom ≫
        (P (iOf O)).homOfLE ((g (iOf O)).preimage_mono h)
      isPullback_res := by
        intro O' O h
        show IsPullback ((θ O' O h).hom ≫
            (P (iOf O)).homOfLE ((g (iOf O)).preimage_mono h))
          (g (iOf O') ∣_ O'.val) (g (iOf O) ∣_ O.val) (W.homOfLE h)
        exact IsPullback.of_iso
          (Scheme.Hom.isPullback_morphismRestrict_homOfLE (g (iOf O)) h) (θ O' O h).symm
          (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [Category.assoc])
          (by simp [← hθ' h]) (by simp)
          (by simp)
      res_trans := by
        intro A1 B1 C1 hAB hBC
        show (θ A1 C1 (hAB.trans hBC)).hom ≫
            (P (iOf C1)).homOfLE ((g (iOf C1)).preimage_mono (hAB.trans hBC)) =
          ((θ A1 B1 hAB).hom ≫
            (P (iOf B1)).homOfLE ((g (iOf B1)).preimage_mono hAB)) ≫
          ((θ B1 C1 hBC).hom ≫
            (P (iOf C1)).homOfLE ((g (iOf C1)).preimage_mono hBC))
        haveI := hsep (iOf C1)
        haveI := hred (iOf A1)
        apply hom_ext_over ((g (iOf C1) ∣_ C1.val) ≫ C1.val.ι)
          (mono_morphismRestrict_comp_morphismRestrict_ι (g (iOf C1)) (hgU (iOf C1)) C1.val)
        · simp only [Category.assoc, hres_proj2]
        · have hm_eq : ((θ A1 C1 (hAB.trans hBC)).hom ≫
                (P (iOf C1)).homOfLE ((g (iOf C1)).preimage_mono (hAB.trans hBC))) ≫
              ((g (iOf C1) ∣_ C1.val) ≫ C1.val.ι) =
            (g (iOf A1) ∣_ A1.val) ≫ A1.val.ι := by
            rw [← Category.assoc, hres_proj (hAB.trans hBC), Category.assoc, Scheme.homOfLE_ι]
          rw [hm_eq]
          have hset : ((((g (iOf A1) ∣_ A1.val) ≫ A1.val.ι) ⁻¹ᵁ U :
                ((g (iOf A1) ⁻¹ᵁ A1.val).toScheme).Opens) :
                Set ((g (iOf A1) ⁻¹ᵁ A1.val).toScheme)) =
              ((((g (iOf A1) ∣_ A1.val) ⁻¹ᵁ (A1.val.ι ⁻¹ᵁ U) :
                ((g (iOf A1) ⁻¹ᵁ A1.val).toScheme).Opens)) :
                Set ((g (iOf A1) ⁻¹ᵁ A1.val).toScheme)) := by
            ext t
            simp only [Scheme.Hom.coe_preimage, Set.mem_preimage, Scheme.Hom.comp_apply]
          rw [hset]
          exact dense_preimage_morphismRestrict (g (iOf A1)) (hgd (iOf A1)) A1.val }
  obtain ⟨X, f, chart, hchart, -⟩ := D.exists_isPullback_res_comp hB
  refine ⟨X, f, fun i => ?_⟩
  set ViB : B := ⟨V i, ⟨i, le_refl _⟩⟩ with hViB
  have hcharti : IsPullback (D.proj ViB) (chart ViB) (V i).ι f := hchart ViB
  set e0 : (f ⁻¹ᵁ V i).toScheme ≅ D.obj ViB :=
    (isPullback_morphismRestrict f (V i)).isoPullback.trans hcharti.isoPullback.symm with he0def
  have he0 : e0.hom ≫ D.proj ViB = f ∣_ V i := by
    simp only [he0def, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      IsPullback.isoPullback_inv_fst, IsPullback.isoPullback_hom_fst]
  haveI := hsep (iOf ViB)
  haveI := hsep i
  haveI := hred (iOf ViB)
  haveI := hred i
  have hex : ∃ e : (g (iOf ViB) ⁻¹ᵁ V i).toScheme ≅ P i,
      e.hom ≫ g i = (g (iOf ViB) ∣_ V i) ≫ (V i).ι := by
    apply exists_iso_of_locally_iso (V i) ((g (iOf ViB) ∣_ V i) ≫ (V i).ι) (g i)
    · exact hrange (iOf ViB) (V i)
    · exact hgV i
    · exact mono_morphismRestrict_comp_morphismRestrict_ι (g (iOf ViB)) (hgU (iOf ViB)) (V i)
    · exact hgU i
    · exact hdense (iOf ViB) (V i)
    · exact hgd i
    · intro x hx
      have hx1 : x ∈ V (iOf ViB) := hiOf ViB hx
      obtain ⟨O₁, hxO₁, e, he⟩ := hloc (iOf ViB) i x ⟨hx1, hx⟩
      obtain ⟨e', he'⟩ := exists_iso_preimage_comp_morphismRestrict_of_exists_iso_preimage
        (g (iOf ViB)) (g i) (hgU (iOf ViB)) (hgU i) (hgd (iOf ViB)) (hgd i) (V i) O₁ e he
      obtain ⟨β, hβ⟩ := exists_iso_preimage_comp_morphismRestrict (g i) (V i) (O₁ ⊓ V i)
      obtain ⟨τ, hτ⟩ := iso_preimage_of_le_eq (g i) (A := V i ⊓ (O₁ ⊓ V i)) inf_le_right
        (le_inf inf_le_right le_rfl)
      refine ⟨O₁ ⊓ V i, ⟨hxO₁, hx⟩, e'.trans (β.trans τ), ?_⟩
      have hτ2 : τ.hom ≫ (g i ∣_ (O₁ ⊓ V i)) ≫ (O₁ ⊓ V i).ι =
          (g i ∣_ (V i ⊓ (O₁ ⊓ V i))) ≫ (V i ⊓ (O₁ ⊓ V i)).ι := by
        rw [← Category.assoc, hτ, Category.assoc, Scheme.homOfLE_ι]
      have he'2 : e'.hom ≫ (((g i ∣_ V i) ≫ (V i).ι) ∣_ (O₁ ⊓ V i)) ≫ (O₁ ⊓ V i).ι =
          (((g (iOf ViB) ∣_ V i) ≫ (V i).ι) ∣_ (O₁ ⊓ V i)) ≫ (O₁ ⊓ V i).ι := by
        rw [← Category.assoc, he']
      apply (cancel_mono (O₁ ⊓ V i).ι).mp
      simp only [Iso.trans_hom, Category.assoc, hτ2, hβ, he'2]
  obtain ⟨e1, he1⟩ := hex
  refine ⟨e0.trans e1, ?_⟩
  calc (e0.trans e1).hom ≫ g i = e0.hom ≫ (D.proj ViB ≫ (V i).ι) := by
        rw [Iso.trans_hom, Category.assoc, he1]
    _ = (f ∣_ V i) ≫ (V i).ι := by
        rw [← Category.assoc, he0]
    _ = (f ⁻¹ᵁ V i).ι ≫ f := morphismRestrict_ι f (V i)

end HodgeAtoms
