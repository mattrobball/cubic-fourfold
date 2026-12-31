module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.square_zero_etale_kernel
public import StacksFrontier.CategoryTheory.Sites.Cohomology.LocalQuasiIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import StacksFrontier.CategoryTheory.Sites.RingSheafSections

public section

open CategoryTheory Limits Opposite
namespace HodgeAtoms.Stack
universe w

/-- On a covering class, e.g. the affine objects, assume the inverse images
of representables have a universal point and the ring map there is a
square-zero quotient. Then the sheaf map is locally surjective with
sectionwise square-zero kernel, even away from the covering class. -/
theorem ringedInverseImage_affineQuotient
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (g : GeometricMorphism J K) {A : Sheaf J CommRingCat.{w}} {B : Sheaf K CommRingCat.{w}}
    (φ : (Sheaf.ringedInverseImage g).obj A ⟶ B) {P : D → Prop}
    (cover : Stacks.Sites.CoversByProperty P K)
    (test : ∀ U, P U → ∃ (V : C)
      (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)),
      (∀ W : C, ∀ t : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op U),
        ∃ k : V ⟶ W, (g.L.map ((presheafToSheaf J (Type w)).map (yoneda.map k))).hom.app
          (op U) p = t) ∧
      Function.Surjective (cotangentPulledBackRingSections g φ p) ∧
      ∀ a b, cotangentPulledBackRingSections g φ p a = 0 →
        cotangentPulledBackRingSections g φ p b = 0 → a * b = 0) :
    Sheaf.IsLocallySurjective φ ∧ ∀ U, ∀ x y : ((Sheaf.ringedInverseImage g).obj A).obj.obj (op U),
      φ.hom.app (op U) x = 0 → φ.hom.app (op U) y = 0 → x * y = 0 := by
  let R := ((Sheaf.ringedInverseImage g).obj A).obj
  obtain ⟨loc, ev⟩ := ringedInverseImage_sections_locally_pulledBack g A
  constructor
  · constructor
    intro U y
    apply K.superset_covering _ (cover U)
    rintro W _ ⟨V, a, b, hV, rfl⟩
    obtain ⟨Z, p, -, sur, -⟩ := test V hV
    obtain ⟨z, hz⟩ := sur (B.obj.map b.op y)
    refine ⟨R.map a.op (cotangentPulledBackRingSections g (𝟙 _) p z), ?_⟩
    rw [NatTrans.naturality_apply, ← ev φ, hz]
    simp
  intro U x y hx hy
  obtain ⟨S,hS,s⟩ := loc U x
  obtain ⟨T,hT,t⟩ := loc U y
  apply Stacks.Sites.RingSections.section_eq_of_locally_eq K
    ((Sheaf.ringedInverseImage g).obj A).property (K.intersection_covering hS hT)
  intro W f hf
  apply Stacks.Sites.RingSections.section_eq_of_locally_eq K
    ((Sheaf.ringedInverseImage g).obj A).property (cover W)
  rintro L _ ⟨V, a, b, hV, rfl⟩
  obtain ⟨Z, p, univ, -, zero⟩ := test V hV
  let r := cotangentPulledBackRingSections g (A := A) (𝟙 _) p
  have lift (v : R.obj (op U)) (hv : φ.hom.app (op U) v = 0)
      (d : ∃ (Y : C)
        (q : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj Y))).obj.obj (op W))
        (z : A.obj.obj (op Y)), cotangentPulledBackRingSections g (𝟙 _) q z = R.map f.op v) :
      ∃ z, r z = R.map b.op (R.map f.op v) ∧ cotangentPulledBackRingSections g φ p z = 0 := by
    obtain ⟨Y,q,z,hz⟩ := d
    obtain ⟨k,hk⟩ := univ Y ((g.L.obj _).obj.map b.op q)
    have h : r ((A.obj.map k.op).hom z) = R.map b.op (R.map f.op v) :=
      (cotangentPulledBackRingSections_id_map_restrict g (A := A) b k q p hk.symm z).symm.trans
        (congrArg (R.map b.op) hz)
    refine ⟨_, h, (ev φ p _).trans ?_⟩
    change φ.hom.app _ (r _) = _
    rw [h, NatTrans.naturality_apply, NatTrans.naturality_apply, hv, map_zero, map_zero]
  obtain ⟨z,hz,hz'⟩ := lift x hx (s f hf.1)
  obtain ⟨w,hw,hw'⟩ := lift y hy (t f hf.2)
  change R.map (a ≫ b).op (R.map f.op (x * y)) = R.map (a ≫ b).op (R.map f.op 0)
  rw [op_comp, R.map_comp, CommRingCat.comp_apply, CommRingCat.comp_apply,
    map_mul, map_mul, ← hz, ← hw, ← map_mul, zero z w hz' hw', map_zero, map_zero, map_zero,
    map_zero, map_zero]
end HodgeAtoms.Stack
