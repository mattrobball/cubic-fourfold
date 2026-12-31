module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_morphism
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.ambient_coordinates

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees _root_.AlgebraicGeometry

/-- Choose an étale neighborhood on which every affine étale refinement
induces smooth transport of the double deformation for a chart change. -/
theorem regularSpecialization_reesRefinement {X S : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S} {c c' : RelativeConeEmbeddingChart p}
    [IsAffine c.P] (d : RelativeConeAmbientComparisonData c c') (z : c'.U) :
    ∃ (A : Scheme.{0}) (a : A ⟶ c'.P), Etale a ∧ c'.i z ∈ Set.range a ∧
      ∀ {H Z : Scheme.{0}} [IsAffine H] (h : H ⟶ A) [Etale h]
        (k : Z ⟶ H) (s : Z ⟶ c'.U) (_ : IsPullback k s (h ≫ a) c'.i)
        (I : Ideal Γ(c.P, ⊤)) (K : Ideal Γ(H, ⊤)),
        let b := (h ≫ a) ≫ d.ambientMap
        let J := RingHom.ker c.i.appTop.hom
        let L := RingHom.ker k.appTop.hom
        I.map b.appTop.hom = K →
        ∃ φ : doubleExtRees I J →+* doubleExtRees K L,
          Smooth (Spec.map (CommRingCat.ofHom φ)) ∧ φ (u I J) = u K L ∧ φ (v I J) = v K L ∧
          ∀ (x : doubleExtRees I J) (t : ℤ × ℤ), (φ x).val.coeff t = b.appTop (x.val.coeff t) := by
  obtain ⟨W, A, B, hB, r, _, ⟨w, rfl⟩, a, b, m, n, l, f, ha, hb, hf,
    eq, sq, sn, sf⟩ := regularSpecialization_ambientCoordinates d z
  refine ⟨A, a, ha, ⟨m w, ?_⟩, ?_⟩
  · exact congrArg (fun g : W ⟶ c'.P => g w) sq.w
  intro H Z hH h hh k s sk I K t J L e
  let j := sq.lift (k ≫ h) s (by rw [Category.assoc, sk.w])
  have hj : k ≫ h = j ≫ m := (sq.lift_fst _ _ _).symm
  have sp : IsPullback k j h m := (sq.paste_vert_iff hj).mp (by
    rw [show j ≫ r = s from sq.lift_snd _ _ _]
    exact sk)
  have := c.isClosedImmersion
  refine regularSpecialization_reesMorphism c.i b n (r ≫ d.chartMap) sn (h ≫ f) k
    (j ≫ 𝟙 W) (sp.paste_vert sf) t ?_ I K e
  unfold t
  rw [Category.assoc, eq, Category.assoc]

end HodgeAtoms.Stack
