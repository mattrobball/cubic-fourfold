module
public import HodgeAtoms.Nodes.Concepts.marked_curve_infinitesimal_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_axis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.vector_map
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

public section
open CategoryTheory Opposite AlgebraicGeometry
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

/-- A marked vector expressed in nodal coordinates lies on an axis after
every geometric specialization, hence also over each residue field. -/
theorem bigJFixed_vector_axis {R : CommRingCat.{0}} {n : ℕ}
    (X : MarkedCurveFamily (Spec R) n) (i : Fin n)
    {D : Scheme.{0}} (l : X.space.left.obj ⟶ yoneda.obj D)
    {B : Type} [CommRing B] (g : Spec (.of B) ⟶ D) [Etale g]
    (L : ModuleCat.{0} R) (u : markedCurveInfinitesimalLifts X i L) :
    letI : Module (MulOpposite R) L := Module.compHom L (RingEquiv.toOpposite R).symm.toRingHom
    letI : IsCentralScalar R L := ⟨fun _ _ => rfl⟩
    ∀ (ρ : B →+* TrivSqZeroExt R L) (_hρ : Spec.map (CommRingCat.ofHom ρ) ≫ g = l.app _ u.val)
      (x y : B) (_hxy : x * y = 0) (_hx : (ρ x).fst = 0) (_hy : (ρ y).fst = 0)
      (I : Ideal R) [I.IsMaximal] (f : L →ₗ[R] R),
      Ideal.Quotient.mk I (f (ρ x).snd) * Ideal.Quotient.mk I (f (ρ y).snd) = 0 := by
  let _ : Module (MulOpposite R) L := Module.compHom L (RingEquiv.toOpposite R).symm.toRingHom
  let _ : IsCentralScalar R L := ⟨fun _ _ => rfl⟩
  intro ρ hρ x y hxy hx hy I hm f
  let _ := Ideal.Quotient.field I
  let K := AlgebraicClosure (R ⧸ I)
  let j := algebraMap (R ⧸ I) K
  let φ := j.comp (Ideal.Quotient.mk I)
  obtain ⟨F,hF,hG,hl,-⟩ := bigJFixed_vector_map φ (fun z => φ (f z))
    (by intros; simp) (by intros; simp)
  let r := Spec.map (CommRingCat.ofHom F)
  let π := Spec.map (CommRingCat.ofHom φ)
  let V := Spec (.of (DualNumber K))
  let z := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom)
  let t := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R L).toRingHom)
  let b := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K K))
  let v : yoneda.obj V ⟶ X.space.left.obj := yonedaEquiv.symm (X.space.left.obj.map r.op u.val)
  have hz : z ≫ r = π ≫ t := by
    unfold z r π t
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    ext a
    exact hF a
  have hv : yoneda.map z ≫ v = yoneda.map π ≫ (X.marking i).hom := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    change X.space.left.obj.map z.op (X.space.left.obj.map r.op u.val) = _
    rw [← Functor.map_comp_apply, ← op_comp, hz, op_comp, Functor.map_comp_apply]
    erw [u.property.2]
    exact (NatTrans.naturality_apply (X.marking i).hom π.op (𝟙 (Spec R))).symm.trans
      (congrArg ((X.marking i).hom.app _) (Category.comp_id π))
  have hb : v ≫ X.space.hom.hom = yoneda.map (b ≫ π) := by
    apply yonedaEquiv.injective
    erw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    unfold v
    rw [Equiv.apply_symm_apply, NatTrans.naturality_apply, u.property.1]
    change r ≫ Spec.map _ = b ≫ π
    unfold r b π
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    ext a : 2
    exact hl a
  obtain ⟨U,hu,p,hp,d,w,hw,hd⟩ := bigJFixed_marked_smooth R K (CommRingCat.ofHom φ) X i v hv hb
  obtain ⟨a,ha⟩ := yoneda.map_surjective (d ≫ l)
  have he : Spec.map (CommRingCat.ofHom (F.comp ρ)) ≫ g = w ≫ a := by
    change Spec.map (CommRingCat.ofHom ρ ≫ CommRingCat.ofHom F) ≫ g = _
    rw [Spec.map_comp, Category.assoc, hρ]
    apply yoneda.map_injective
    rw [yoneda.map_comp w, ha, ← Category.assoc, hd]
    apply yonedaEquiv.injective
    rw [yonedaEquiv_yoneda_map, yonedaEquiv_comp]
    unfold v
    rw [Equiv.apply_symm_apply]
    exact (NatTrans.naturality_apply l r.op u.val).symm
  have h := bigJFixed_branch_axis p a g w hw (F.comp ρ) he x y hxy
    (by rw [RingHom.comp_apply, hF, hx, map_zero]) (by rw [RingHom.comp_apply, hF, hy, map_zero])
  rw [RingHom.comp_apply, RingHom.comp_apply, hG, hG] at h
  apply j.injective
  rw [map_mul, map_zero]
  exact h
end HodgeAtoms
