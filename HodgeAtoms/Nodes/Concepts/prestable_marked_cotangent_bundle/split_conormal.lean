module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.marked_chart_lifts
public import HodgeAtoms.Nodes.Concepts.GwMarkedSectionCotangentLine.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.module_identifications

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry HodgeAtoms.Nodes.Concepts
open scoped ChangeOfRings

namespace HodgeAtoms.Stack

universe u

/-- The conormal of the split thickening identifies the class of a function
in the kernel with its coefficient in the square-zero summand. -/
theorem markedSplitConormalIso (R : CommRingCat.{u}) (N : ModuleCat.{u} R) :
    letI : Module (MulOpposite R) N :=
      Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
    letI : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
    let A := CommRingCat.of (TrivSqZeroExt R N)
    let k := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R N).toRingHom)
    let J := (Scheme.Modules.pullback k).obj k.ker.sheaf
    ∃ e : J ≅ tilde N, ∀ x : N, ∃ s : Γ(k.ker.sheaf, ⊤),
      (Scheme.ΓSpecIso A).hom (k.ker.sheafι.app ⊤ s) = TrivSqZeroExt.inr x ∧
      e.hom.app ⊤ (((Scheme.Modules.pullbackPushforwardAdjunction k).unit.app k.ker.sheaf).app ⊤ s) =
        tilde.toOpen N ⊤ x := by
  intro A k J
  let : Module (MulOpposite R) N :=
    Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  let : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  let E := TauCeti.SquareZeroExtension.squareZero R R N
  obtain ⟨e, _, h, _⟩ := fixedSourceObstructionChangeIdealModuleIdentifications E (LinearMap.id : N →ₗ[R] N)
  exact ⟨e, h⟩

/-- A presentation of the marked family identifies lifts with maps from
its marked cotangent line to the associated module of coefficients. -/
theorem markedCurveInfinitesimalLifts_tilde {R : CommRingCat.{u}} {n : ℕ}
    (C : MarkedCurveFamily (Spec R) n) (i : Fin n) (N : ModuleCat.{u} R)
    {Y : Scheme.{u}} (q : Y ⟶ Spec R) (a : Spec R ⟶ Y) (ha : a ≫ q = 𝟙 _)
    (e : C.space.left.obj ≅ yoneda.obj Y)
    (hb : e.hom ≫ yoneda.map q = C.space.hom.hom)
    (hm : yoneda.map a ≫ e.inv = (C.marking i).hom) :
    letI : Module (MulOpposite R) N :=
      Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
    letI : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
    let T := Spec (CommRingCat.of (TrivSqZeroExt R N))
    let k := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R N).toRingHom)
    let r := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R N))
    let J := (Scheme.Modules.pullback k).obj k.ker.sheaf
    ∀ β : J ≅ tilde N, ∃ E : (gwMarkedSectionCotangentLine q a ⟶ tilde N) ≃
        markedCurveInfinitesimalLifts C i N,
      ∀ θ, liftPerturbation q k k.ker a (r ≫ a) (e.hom.app (op T) (E θ).val)
        (eqToHom (gwMarkedSectionCotangentLine_eq q a).symm ≫ θ ≫ β.inv) := by
  intro T k r J β
  obtain ⟨F, hF⟩ := markedCurveInfinitesimalLifts_of_chart C i N q a ha e hb hm
  let α := eqToIso (gwMarkedSectionCotangentLine_eq q a)
  refine ⟨(Iso.homCongr α β.symm).trans F, fun θ => ?_⟩
  exact hF (α.inv ≫ θ ≫ β.inv)

end HodgeAtoms.Stack
