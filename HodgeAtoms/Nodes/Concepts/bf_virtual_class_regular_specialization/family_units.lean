module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.finite_descent
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.transfer_tangent
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
namespace HodgeAtoms.Stack
open _root_.AlgebraicGeometry HodgeAtoms.Chow.FirstChernCapCommute
open scoped Classical Pseudofunctor.StrongTrans

/-- Remove the smooth tangent factors simultaneously on a family of
charts. Agreement on arbitrary field points is retained, and the
principal cycles are read at generic fibre lifts. -/
theorem regularSpecialization_familyUnits {I : Type} (X : StackInGroupoids.{0})
    (U V : I → Scheme.{0}) [∀ i, IsLocallyNoetherian (U i)] [∀ i, IsLocallyNoetherian (V i)]
    (t : ∀ i, StackInGroupoids.Hom (schemeStack (U i)) X)
    (p : ∀ i, V i ⟶ U i) [∀ i, Smooth (p i)] [∀ i, GeometricallyIntegral (p i)]
    (S : ∀ i, Finset (V i))
    (hz : ∀ i (z : S i), (p i).asFiber z.val ∈ genericPoints ((p i).fiber (p i z.val)))
    (s : ∀ i (z : S i), ((V i).residueField z.val)ˣ) :
    let obj := fun i {T : Scheme.{0}} (g : T ⟶ U i) => ((t i).app (.mk (op T))).toFunctor.obj
      (show ULift.{1} (Discrete (T ⟶ U i)) from ⟨⟨g⟩⟩)
    let w := fun i (x : S i) => (Scheme.ΓSpecIso ((V i).residueField x.val)).inv (s i x).val
    (∀ (L : Type) [Field L] i j (x : S i) (y : S j)
      (a : Spec (.of L) ⟶ Spec ((V i).residueField x.val))
      (b : Spec (.of L) ⟶ Spec ((V j).residueField y.val)),
      Nonempty (obj i (a ≫ (V i).fromSpecResidueField x.val ≫ p i) ≅
        obj j (b ≫ (V j).fromSpecResidueField y.val ≫ p j)) → a.appTop (w i x) = b.appTop (w j y)) →
    let T := fun i => (S i).image (p i)
    ∃ v : ∀ i (x : T i), ((U i).residueField x.val)ˣ,
      (∀ (L : Type) [Field L] i j (x : T i) (y : T j)
        (a : Spec (.of L) ⟶ Spec ((U i).residueField x.val))
        (b : Spec (.of L) ⟶ Spec ((U j).residueField y.val)),
        Nonempty (obj i (a ≫ (U i).fromSpecResidueField x.val) ≅
          obj j (b ≫ (U j).fromSpecResidueField y.val)) →
        a.appTop ((Scheme.ΓSpecIso _).inv (v i x).val) = b.appTop ((Scheme.ΓSpecIso _).inv (v j y).val)) ∧
      ∀ i (x : V i), (p i).asFiber x ∈ genericPoints ((p i).fiber (p i x)) →
        letI : ∀ y : V i, IsLocallyNoetherian (cycleComponent (V i) y) :=
          fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι (V i) y)
        letI : ∀ y : U i, IsLocallyNoetherian (cycleComponent (U i) y) :=
          fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι (U i) y)
        (∑ z : S i, AlgebraicCycle.map (cycleComponentι (V i) z.val) height height
          (AlgebraicCycle.div (Units.map (cycleComponentFunctionFieldEquiv z.val).toMonoidHom (s i z))) x) =
        ∑ y : T i, AlgebraicCycle.map (cycleComponentι (U i) y.val) height height
          (AlgebraicCycle.div (Units.map (cycleComponentFunctionFieldEquiv y.val).toMonoidHom (v i y))) (p i x) := by
  intro obj w hs T
  have desc (i : I) := regularSpecialization_finiteDescent (p i) (S i) (hz i) (s i)
    (by
      intro z F _ a b hab
      apply hs F i i z z a b
      rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
        ← Category.assoc, hab, Category.assoc]
      exact ⟨Iso.refl _⟩)
  choose v hv hsum using fun i => (desc i).2
  refine ⟨v, ?_, hsum⟩
  intro F _ i j x y a b hab
  obtain ⟨z,rfl⟩ := (desc i).1.surjective x
  obtain ⟨r,rfl⟩ := (desc j).1.surjective y
  apply regularSpecialization_transferTangent (p i) (p j) z.val r.val (s i z) (s j r)
    _ _ (hv i z) (hv j r) a b
  intro L _ g c d hc hd
  apply hs L i j z r c d
  rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Category.assoc, ← Category.assoc, hc, hd, Category.assoc, Category.assoc]
  have nat (m : I) (f : Spec (.of F) ⟶ U m) :
      obj m (g ≫ f) ≅ (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj (obj m f) :=
    (Cat.Hom.toNatIso ((t m).naturality g.op.toLoc)).app
      (show ULift.{1} (Discrete (Spec (.of F) ⟶ U m)) from ⟨⟨f⟩⟩)
  exact ⟨nat i _ ≪≫ (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso hab.some ≪≫ (nat j _).symm⟩

end HodgeAtoms.Stack
