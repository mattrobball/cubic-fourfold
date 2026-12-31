module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.common_zero
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.deformed_chart
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

set_option backward.isDefEq.respectTransparency false in
/-- Given the normal cone chart of the embedding and the graded chart of the
specialized cycle, the first strict axis represents their composite on the
product chart. The map on the second factor is the original cone presentation. -/
theorem regularSpecialization_leftMarking {B₀ : Scheme.{0}} {C N : StackOver B₀}
    (embed : StackOver.Hom C N) (Z : ClosedSubstack C.X)
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (I J : Ideal R) :
    letI : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
    letI : Algebra R I.AssociatedGraded := inferInstanceAs (Algebra R I.AssociatedGraded)
    letI : CommRing J.AssociatedGraded := inferInstanceAs (CommRing J.AssociatedGraded)
    letI : Algebra R J.AssociatedGraded := inferInstanceAs (Algebra R J.AssociatedGraded)
    let B := doubleExtRees I J
    let M : Ideal B := Ideal.span {u I J, v I J}
    let L := I.map (algebraMap R S)
    let K := I.map (algebraMap R J.AssociatedGraded)
    let V := Spec (.of (I.AssociatedGraded ⊗[R] S))
    let D := Spec (.of K.AssociatedGraded)
    let i : D ⟶ Spec (.of (B ⧸ M)) := Spec.map (CommRingCat.ofHom (toRightAssocGradedLift I J))
    let d : Spec (.of L.AssociatedGraded) ⟶ V :=
      Spec.map (CommRingCat.ofHom ((normalConeBaseChangeAlgebra S I).toRingHom.comp
        (Algebra.TensorProduct.comm R I.AssociatedGraded S).toRingHom))
    ∀ (F : S →ₐ[R] J.AssociatedGraded) (h : L ≤ K.comap F.toRingHom)
      (p : StackInGroupoids.Hom (schemeStack (Spec (.of L.AssociatedGraded))) C.X)
      (x : StackInGroupoids.Hom (schemeStack V) N.X)
      (_ : IsTwoCartesian p (schemeStackMap d) embed.left x)
      (a : StackInGroupoids.Hom (schemeStack D) Z.toStack)
      (_ : IsTwoCartesian a (schemeStackMap
        (Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map F.toRingHom h))))
        (Z.inclusionOver C).left p),
      let t : Spec (.of (B ⧸ M)) ⟶ V := Spec.map (CommRingCat.ofHom (tensorToQuot I J).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id R I.AssociatedGraded) F).toRingHom)
      IsTwoCartesian a (schemeStackMap (i ≫ t)) ((Z.inclusionOver C).left.vcomp embed.left) x := by
  intro B M L K V D i d F h p x sq a ha t
  let : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
  let : Algebra R I.AssociatedGraded := inferInstanceAs (Algebra R I.AssociatedGraded)
  let : CommRing J.AssociatedGraded := inferInstanceAs (CommRing J.AssociatedGraded)
  let : Algebra R J.AssociatedGraded := inferInstanceAs (Algebra R J.AssociatedGraded)
  have eg : F.toRingHom.comp (algebraMap R S) = algebraMap R J.AssociatedGraded :=
    RingHom.ext F.commutes
  have he : I ≤ K.comap (F.toRingHom.comp (algebraMap R S)) := by
    rw [eg]
    exact Ideal.le_comap_map
  have comp : (Ideal.AssociatedGraded.map F.toRingHom h).comp
      (Ideal.AssociatedGraded.map (algebraMap R S) (I := I) Ideal.le_comap_map) =
      Ideal.AssociatedGraded.map (algebraMap R J.AssociatedGraded) (I := I) Ideal.le_comap_map := by
    rw [Ideal.AssociatedGraded.map_comp _ _ _ _ he]
    congr 1
  have eq : i ≫ t = Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map F.toRingHom h)) ≫ d := by
    dsimp only [t, d]
    rw [← Category.assoc, (regularSpecialization_commonZero I J).2.2.2.2.2.2.2.1,
      ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    change normalConeBaseChangeAlgebra J.AssociatedGraded I
        ((Algebra.TensorProduct.comm R I.AssociatedGraded J.AssociatedGraded)
          (Algebra.TensorProduct.map (AlgHom.id R I.AssociatedGraded) F z)) =
      Ideal.AssociatedGraded.map F.toRingHom h
        (normalConeBaseChangeAlgebra S I ((Algebra.TensorProduct.comm R I.AssociatedGraded S) z))
    induction z using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul y z =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.comm_tmul]
      change F z •
          Ideal.AssociatedGraded.map (algebraMap R J.AssociatedGraded) (I := I) Ideal.le_comap_map y =
        Ideal.AssociatedGraded.map F.toRingHom h
          (z •
            Ideal.AssociatedGraded.map (algebraMap R S) (I := I) Ideal.le_comap_map y)
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, Ideal.AssociatedGraded.map_algebraMap, ← comp]
      rfl
  rw [eq, schemeStackMap_comp_eq]
  exact isTwoCartesian_paste_top ha sq

end HodgeAtoms.Stack
