module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.axis_overlap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.residue_lift
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.field_compare

public section
open CategoryTheory Opposite AlgebraicGeometry Order TauCeti.AlgebraicGeometry
open _root_.AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- The residue units on marked charts agree on field-valued overlaps
if simultaneous lifts admit smooth comparisons of the two parameters. -/
theorem regularSpecialization_axisUnits {K : Type} [Field K]
    (N : StackOver (Spec (.of K))) {M : Type} (U V : M → Scheme.{0})
    (τ : ∀ m, StackInGroupoids.Hom (schemeStack (U m)) N.X)
    (q : ∀ m, V m ⟶ U m)
    (B : M → CommRingCat.{0}) [∀ m, IsDomain (B m)] (u v : ∀ m, B m)
    (hB : ∀ m, IsLocallyNoetherian (Spec (B m))) (hu : ∀ m, u m ≠ 0)
    (T : M → Scheme.{0}) (l : ∀ m, T m ⟶ Spec (B m))
    (hl : ∀ m (y : Spec (B m)), y ∈ Set.range (l m) ↔ u m ∈ y.asIdeal ∧ v m ∈ y.asIdeal)
    (t : ∀ m, T m ⟶ V m) [∀ m, AlgebraicGeometry.IsClosedImmersion (t m)]
    (S : ∀ m, Finset (V m)) (s : ∀ m (y : S m), ((V m).residueField y.val)ˣ)
    (hs : ∀ m (y : S m), ∃ (z : T m) (e : y.val = t m z) (r : (Spec (B m)).residueField (l m z)),
      coheight (l m z) = 1 ∧
      (t m).residueFieldMap z (((V m).residueFieldCongr e).hom (s m y).val) = (l m).residueFieldMap z r ∧
      ∀ (P : CommRingCat.{0}) [IsDomain P] (p : Spec P ⟶ Spec (.of K)) [LocallyOfFiniteType p]
        (φ : B m ⟶ P) (_ : Smooth (Spec.map φ)) (w : Spec P) (hw : coheight w = 1)
        (ew : Spec.map φ w = l m z),
        (Spec.map φ).residueFieldMap w (((Spec (B m)).residueFieldCongr ew).inv r) =
          (regularSpecialization_chartNorm P p (φ (u m)) (φ (v m)) w hw).choose) :
    let obj := fun m {S : Scheme.{0}} (a : S ⟶ U m) =>
      ((τ m).app (.mk (op S))).toFunctor.obj (show ULift.{1} (Discrete (S ⟶ U m)) from ⟨⟨a⟩⟩)
    (∀ (L : Type) [Field L] (m n : M) (a : Spec (.of L) ⟶ T m) (b : Spec (.of L) ⟶ T n),
      Nonempty (obj m (a ≫ t m ≫ q m) ≅ obj n (b ≫ t n ≫ q n)) →
      ∃ (P : CommRingCat.{0}) (_ : IsDomain P) (p : Spec P ⟶ Spec (.of K)) (_ : LocallyOfFiniteType p)
        (f : B m ⟶ P) (g : B n ⟶ P),
        Smooth (Spec.map f) ∧ Smooth (Spec.map g) ∧ f (u m) = g (u n) ∧ f (v m) = g (v n) ∧
        ∃ (L' : Type) (_ : Field L') (r : Spec (.of L') ⟶ Spec (.of L)) (c : Spec (.of L') ⟶ Spec P),
          c ≫ Spec.map f = r ≫ a ≫ l m ∧ c ≫ Spec.map g = r ≫ b ≫ l n) →
    let w := fun i (x : S i) => (Scheme.ΓSpecIso ((V i).residueField x.val)).inv (s i x).val
    ∀ (L : Type) [Field L] i j (x : S i) (y : S j)
      (a : Spec (.of L) ⟶ Spec ((V i).residueField x.val))
      (b : Spec (.of L) ⟶ Spec ((V j).residueField y.val)),
      Nonempty (obj i (a ≫ (V i).fromSpecResidueField x.val ≫ q i) ≅
        obj j (b ≫ (V j).fromSpecResidueField y.val ≫ q j)) → a.appTop (w i x) = b.appTop (w j y) := by
  intro obj overlap w L _ m n x y a b hab
  obtain ⟨z, ez, r, hz, hr, nr⟩ := hs m x
  obtain ⟨z', ez', r', hz', hr', nr'⟩ := hs n y
  obtain ⟨a₁, a₂, ea, ea', va⟩ :=
    regularSpecialization_residueLift (t m) (l m) _ _ ez _ _ hr a
  obtain ⟨b₁, b₂, eb, eb', vb⟩ :=
    regularSpecialization_residueLift (t n) (l n) _ _ ez' _ _ hr' b
  obtain ⟨P, hP, p, ft, f, g, hf, hg, ef, eg, L', hL', j, c, cf, cg⟩ :=
    overlap L m n a₁ b₁ (by
      rw [← Category.assoc, ← Category.assoc b₁, ea, eb, Category.assoc, Category.assoc b]
      exact hab)
  rw [ea'] at cf
  rw [eb'] at cg
  have : IsLocallyNoetherian (Spec (B m)) := hB m
  exact va.trans ((regularSpecialization_fieldCompare (Spec.map f) (Spec.map g)
    _ _ r r' a₂ b₂ j c cf cg
    (regularSpecialization_axisOverlap (B m) (B n) P p f g hf (u m) (v m) (u n) (v n)
      ef eg (hu n) _ _ hz hz' ((hl m _).mp (Set.mem_range_self z)).1 r r'
      (nr P p f hf) (nr' P p g hg))).trans vb.symm)

end HodgeAtoms.Stack
