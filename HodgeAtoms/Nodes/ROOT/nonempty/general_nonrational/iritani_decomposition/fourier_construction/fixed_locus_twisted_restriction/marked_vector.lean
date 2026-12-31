module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.line_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.overlap_branch

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

/-- The universal first-order vector of a marking distinguishes coefficient
maps and is compatible with every change of affine test. -/
theorem bigJFixed_marked_vector {n : ℕ} (i : Fin n)
    (hG : IsGroupoidValued (markedCurveStack.{0} n))
    (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
    (L : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG,hS⟩)
    (h : IsPrestableMarkedCotangentRepresentation i hG hS L) :
    let obj {R : CommRingCat.{0}} (x : Family n (Spec R)) :
        (markedCurveStack n).CoGrothendieck := ⟨Spec R, x⟩
    let sections {R : CommRingCat.{0}} (x : Family n (Spec R)) : ModuleCat.{0} R :=
      (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj (L.carrier.val.obj (op (obj x)))
    letI {R : CommRingCat.{0}} (N : ModuleCat.{0} R) : Module (MulOpposite R) N :=
      Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
    letI {R : CommRingCat.{0}} (N : ModuleCat.{0} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
    ∃ v : ∀ (R : CommRingCat.{0}) (x : Family n (Spec R)),
        markedCurveInfinitesimalLifts (familyOf x) i (sections x),
      (∀ (R : CommRingCat.{0}) (x : Family n (Spec R)) (P : ModuleCat.{0} R),
        Function.Injective (fun φ : sections x ⟶ P =>
          (familyOf x).space.left.obj.map (Spec.map (CommRingCat.ofHom
            (TrivSqZeroExt.map φ.hom).toRingHom)).op (v R x).val)) ∧
      ∀ {R A : CommRingCat.{0}} (f : R ⟶ A) (x : Family n (Spec A)) (y : Family n (Spec R))
        (t : obj x ⟶ obj y) (_ht : t.base = Spec.map f)
        {B : Type} [CommRing B] {Z Z' : Schemeᵒᵖ ⥤ Type}
        (j : (familyOf y).space.left.obj ⟶ Z)
        (k : (familyOf x).space.left.obj ⟶ Z') (q : Z' ⟶ Z)
        (_hcomm : k ≫ q = HodgeAtoms.markedCurveTotalMap t ≫ j)
        (P : yoneda.obj (Spec (.of B)) ⟶ Z) (ρ : B →+* TrivSqZeroExt R (sections y))
        (_hρ : P.app _ (Spec.map (CommRingCat.ofHom ρ)) = j.app _ (v R y).val),
      ∃ τ : B →+* TrivSqZeroExt A (sections x), (∀ z, (τ z).fst = f (ρ z).fst) ∧
        (∀ z, (τ z).snd = L.carrier.val.map t.op (ρ z).snd) ∧
        P.app _ (Spec.map (CommRingCat.ofHom τ)) = q.app _ (k.app _ (v A x).val) := by
  intro obj sections
  let {R : CommRingCat.{0}} (N : ModuleCat.{0} R) : Module (MulOpposite R) N :=
    Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  let {R : CommRingCat.{0}} (N : ModuleCat.{0} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  obtain ⟨v,hv,hn⟩ := bigJFixed_branch_universal i hG hS L h
  refine ⟨v,hv,?_⟩
  intro R A f x y t ht B _ Z Z' j k q hcomm P ρ hρ
  obtain ⟨ha,hs⟩ := bigJFixed_line_map L f x y t ht
  exact bigJFixed_overlap_branch (L := sections y) (M := sections x) f (fun z : sections y => (L.carrier.val.map t.op z : sections x))
    ha hs j k (HodgeAtoms.markedCurveTotalMap t) q hcomm (v R y).val (v A x).val
    (hn f x y t ht) P ρ hρ
end HodgeAtoms.Stack
