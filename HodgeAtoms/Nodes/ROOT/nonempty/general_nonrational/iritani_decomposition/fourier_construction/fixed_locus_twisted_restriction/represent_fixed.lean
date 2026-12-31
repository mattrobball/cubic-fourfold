module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_neighbourhood
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.finite_tests
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Retract
import TauCeti.AlgebraicGeometry.Restrict

public section
open AlgebraicGeometry CategoryTheory Limits Opposite
open scoped MonObj
namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1)))

/-- The scheme of fixed points of the lifted rank-one action is smooth, including
at the level of its functor on nonreduced schemes. -/
theorem bigJFixed_represent_fixed (Y : Over S) [IsNoetherian Y.left]
    [IsSeparated Y.hom] [Smooth Y.hom] [ModObj T Y] :
    ∃ (Q : Over S) (i : Q ⟶ Y), IsClosedImmersion i.left ∧ Smooth Q.hom ∧
      i ∈ (fixedPointFunctor T Y).obj (op Q) ∧
      ∀ (U : Over S) (f : U ⟶ Y), f ∈ (fixedPointFunctor T Y).obj (op U) →
        ∃ b : U.left ⟶ Q.left, b ≫ i.left = f.left := by
  obtain ⟨G,grp,fin,σ,test⟩ := bigJFixed_torsion_subgroup Y
  let e := fun g => equalizer.ι (σ g).asIso.hom (𝟙 Y)
  let J := ⨆ g, (e g).left.ker
  let Q := Over.mk (J.subschemeι ≫ Y.hom)
  let i : Q ⟶ Y := Over.homMk J.subschemeι rfl
  have hi : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion J.subschemeι)
  have fix : i ∈ (fixedPointFunctor T Y).obj (op Q) := by
    apply (test Q i).mpr
    intro g
    have le : (e g).left.ker ≤ i.left.ker := by
      change _ ≤ J.subschemeι.ker
      rw [Scheme.IdealSheafData.ker_subschemeι]
      exact le_iSup (fun g => (e g).left.ker) g
    have eq := IsClosedImmersion.lift_fac (e g).left i.left le
    apply Over.OverMorphism.ext
    change i.left ≫ (σ g).asIso.hom.left = i.left
    rw [← eq, Category.assoc, ← Over.comp_left]
    unfold e
    rw [equalizer.condition, Over.comp_left, Over.id_left, Category.comp_id]
  have fac (U : Over S) (f : U ⟶ Y) (hf : f ∈ (fixedPointFunctor T Y).obj (op U)) :
      ∃ b : U.left ⟶ Q.left, b ≫ i.left = f.left := by
    have le : i.left.ker ≤ f.left.ker := by
      change J.subschemeι.ker ≤ _
      rw [Scheme.IdealSheafData.ker_subschemeι]
      apply iSup_le
      intro g
      have he := ((test U f).mp hf g).trans (Category.comp_id f).symm
      rw [← congrArg Over.Hom.left (equalizer.lift_ι f he)]
      exact Scheme.Hom.le_ker_comp _ _
    exact ⟨_,IsClosedImmersion.lift_fac i.left f.left le⟩
  refine ⟨Q,i,hi,?_,fix,fac⟩
  let : IsZariskiLocalAtSource (@Smooth.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  refine IsZariskiLocalAtSource.of_forall_exists_ι_comp (P := @Smooth.{0}) (f := Q.hom) ?_
  intro x
  obtain ⟨V,u,hu,hx,Z,j,sm,_,hj,t,ht⟩ := bigJFixed_fixed_neighbourhood Y Q i fix x
  obtain ⟨r,hr⟩ := fac Z j hj
  have tr : t ≫ r = u := (cancel_mono i.left).mp (by rw [Category.assoc,hr,ht])
  let A := u.opensRange
  let a := IsOpenImmersion.lift u A.ι (by rw [A.range_ι]; exact le_rfl)
  have ha : a ≫ u = A.ι := IsOpenImmersion.lift_fac _ _ _
  let B := r ⁻¹ᵁ A
  have sub : Set.range (a ≫ t) ⊆ Set.range B.ι := by
    rw [B.range_ι]
    rintro _ ⟨z,rfl⟩
    change r ((a ≫ t) z) ∈ A
    rw [← Scheme.Hom.comp_apply,Category.assoc,tr,ha]
    exact z.property
  let b := IsOpenImmersion.lift B.ι (a ≫ t) sub
  let c := r.resLE A B le_rfl
  have hc : c ≫ A.ι = B.ι ≫ r := Scheme.Hom.resLE_comp_ι r (U := A) (V := B) le_rfl
  refine ⟨A,hx,Smooth.of_retract_of_comp_eq _ (B.ι ≫ Z.hom) b c ?_ ?_⟩
  · apply (cancel_mono A.ι).mp
    rw [Category.assoc,hc,← Category.assoc,IsOpenImmersion.lift_fac,Category.assoc,tr,ha,
      Category.id_comp]
  · rw [← Category.assoc,hc,Category.assoc,← Over.w i,← Category.assoc r,hr,Over.w]
end HodgeAtoms
