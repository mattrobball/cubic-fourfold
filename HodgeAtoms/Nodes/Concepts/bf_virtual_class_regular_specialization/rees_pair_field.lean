module
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_field_vector.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.coordinate_span
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_correct

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_refinement
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.smooth_neighborhood

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees _root_.AlgebraicGeometry

/-- Both ambient comparison maps lift on the same affine neighborhood,
with the same two parameters and coefficientwise pullback on each side.
The first lift admits arbitrary vertical corrections on the second axis. -/
theorem regularSpecialization_reesPairField {X S : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S} {c d e : RelativeConeEmbeddingChart p}
    [IsAffine c.P] [IsAffine d.P] (a : RelativeConeAmbientComparisonData c e)
    (b : RelativeConeAmbientComparisonData d e) {K : Type} [Field K]
    (π : e.P ⟶ Spec (.of K)) [Smooth π] (z : e.U) :
    ∃ (H : Scheme.{0}) (_ : IsAffine H) (_ : AlgebraicGeometry.IsIntegral H)
      (h : H ⟶ e.P), Etale h ∧ e.i z ∈ Set.range h ∧
      ∀ (I : Ideal Γ(c.P, ⊤)) (J : Ideal Γ(d.P, ⊤)) (M : Ideal Γ(H, ⊤)),
        let f := h ≫ a.ambientMap
        let g := h ≫ b.ambientMap
        let C := RingHom.ker c.i.appTop.hom
        let D := RingHom.ker d.i.appTop.hom
        let L := RingHom.ker (pullback.fst h e.i).appTop.hom
        I.map f.appTop.hom = M → J.map g.appTop.hom = M →
        ∃ (φ : doubleExtRees I C →+* doubleExtRees M L)
          (ψ : doubleExtRees J D →+* doubleExtRees M L),
          Smooth (Spec.map (CommRingCat.ofHom φ)) ∧ Smooth (Spec.map (CommRingCat.ofHom ψ)) ∧
          φ (u I C) = ψ (u J D) ∧ φ (v I C) = ψ (v J D) ∧
          (∀ (x : doubleExtRees I C) (t : ℤ × ℤ), (φ x).val.coeff t = f.appTop (x.val.coeff t)) ∧
          (∀ (x : doubleExtRees J D) (t : ℤ × ℤ), (ψ x).val.coeff t = g.appTop (x.val.coeff t)) ∧
          ∀ {F : Type} [Field F] (t : doubleExtRees I C →+* F) (y : Γ(H, ⊤) →+* F),
            t.comp (algebraMap _ _) = y.comp f.appTop.hom → t (v I C) = 0 → L ≤ RingHom.ker y →
            ∃ x : doubleExtRees M L →+* F, x.comp φ = t ∧ x.comp (algebraMap _ _) = y ∧
            ∀ D : Γ(H, ⊤) →+ F, (∀ u r, r ∈ L → D (u * r) = y u * D r) →
            (∀ u ∈ C, D (f.appTop u) = 0) →
            ∃ w : doubleExtRees M L →+* F, w.comp φ = t ∧ w.comp (algebraMap _ _) = y ∧
              ∀ r ∈ L, ∀ v : doubleExtRees M L, v.val = AddMonoidAlgebra.single (0,1) r →
                w v - x v = D r := by
  have left :
      ∃ (A : Scheme.{0}) (aa : A ⟶ e.P), Etale aa ∧ e.i z ∈ Set.range aa ∧
        ∀ {H Z : Scheme.{0}} [IsAffine H] (h : H ⟶ A) [Etale h]
          (k : Z ⟶ H) (s : Z ⟶ e.U) (_ : IsPullback k s (h ≫ aa) e.i)
          (I : Ideal Γ(c.P, ⊤)) (K : Ideal Γ(H, ⊤)),
          let b := (h ≫ aa) ≫ a.ambientMap
          let J := RingHom.ker c.i.appTop.hom
          let L := RingHom.ker k.appTop.hom
          I.map b.appTop.hom = K →
          ∃ φ : doubleExtRees I J →+* doubleExtRees K L,
            Smooth (Spec.map (CommRingCat.ofHom φ)) ∧ φ (u I J) = u K L ∧ φ (v I J) = v K L ∧
            (∀ (x : doubleExtRees I J) (t : ℤ × ℤ), (φ x).val.coeff t = b.appTop (x.val.coeff t)) ∧
            ∀ {F : Type} [Field F] (t : doubleExtRees I J →+* F) (y : Γ(H, ⊤) →+* F),
              t.comp (algebraMap _ _) = y.comp b.appTop.hom → t (v I J) = 0 → L ≤ RingHom.ker y →
              ∃ x : doubleExtRees K L →+* F, x.comp φ = t ∧ x.comp (algebraMap _ _) = y ∧
              ∀ D : Γ(H, ⊤) →+ F, (∀ u r, r ∈ L → D (u * r) = y u * D r) →
              (∀ u ∈ J, D (b.appTop u) = 0) →
              ∃ w : doubleExtRees K L →+* F, w.comp φ = t ∧ w.comp (algebraMap _ _) = y ∧
                ∀ r ∈ L, ∀ v : doubleExtRees K L, v.val = AddMonoidAlgebra.single (0,1) r →
                  w v - x v = D r := by
    obtain ⟨W, A, B, hB, r, _, ⟨w, rfl⟩, aa, b, m, n, l, f, ha, hb, hf,
      eq, sq, sn, sf⟩ := regularSpecialization_ambientCoordinates a z
    refine ⟨A, aa, ha, ⟨m w, ?_⟩, ?_⟩
    · exact congrArg (fun g : W ⟶ e.P => g w) sq.w
    intro H Z hH h hh k s sk I K t J L e
    let j := sq.lift (k ≫ h) s (by rw [Category.assoc, sk.w])
    have hj : k ≫ h = j ≫ m := (sq.lift_fst _ _ _).symm
    have sp : IsPullback k j h m := (sq.paste_vert_iff hj).mp (by
      rw [show j ≫ r = s from sq.lift_snd _ _ _]
      exact sk)
    have := c.isClosedImmersion
    have et : t = (h ≫ f) ≫ (𝔸(_; B) ↘ B) ≫ b := by
      unfold t
      rw [Category.assoc, eq, Category.assoc]
    obtain ⟨φ, sm, hu, hv, coef⟩ := regularSpecialization_reesMorphism c.i b n (r ≫ a.chartMap) sn
      (h ≫ f) k (j ≫ 𝟙 W) (sp.paste_vert sf) t et I K e
    refine ⟨φ, sm, hu, hv, coef, ?_⟩
    intro F _ point y ht hv' hy
    have lift := regularSpecialization_reesFieldVector c.i b n (r ≫ a.chartMap) sn
      (h ≫ f) k (j ≫ 𝟙 W) (sp.paste_vert sf) t et I K e φ coef point y ht hv' hy
    obtain ⟨x, hx, hb', _⟩ := lift 0
    have span := regularSpecialization_coordinateSpan c.i b n (r ≫ a.chartMap) sn
      (h ≫ f) k (j ≫ 𝟙 W) (sp.paste_vert sf) t et
    exact ⟨x, hx, hb', regularSpecialization_reesCorrect I J K L t.appTop.hom φ coef _ span
      point y lift x hx hb'⟩

  obtain ⟨A, i, hi, ha, ea⟩ := left
  obtain ⟨B, j, hj, hb, eb⟩ := regularSpecialization_reesRefinement b z
  obtain ⟨H, hH, hI, r, s, hr, hs, eq, hz⟩ :=
    regularSpecialization_smoothNeighborhood π i j (e.i z) ha hb
  refine ⟨H, hH, hI, r ≫ i, inferInstance, hz, ?_⟩
  intro I J M f g C D L ef eg
  have sq := IsPullback.of_hasPullback (r ≫ i) e.i
  obtain ⟨φ, hφ, uφ, vφ, cφ, lift⟩ := ea r _ _ sq I M ef
  have aux := eb s (pullback.fst (r ≫ i) e.i) (pullback.snd (r ≫ i) e.i)
    (by rw [← eq]; exact sq) J M
  rw [← eq] at aux
  obtain ⟨ψ, hψ, uψ, vψ, cψ⟩ := aux eg
  exact ⟨φ, ψ, hφ, hψ, uφ.trans uψ.symm, vφ.trans vψ.symm, cφ, cψ, lift⟩

end HodgeAtoms.Stack
