module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear

public noncomputable section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Classical
namespace HodgeAtoms

theorem qrrComponentDegreeTransport {K : Type} [Field K] [IsAlgClosed K]
    {C D : Scheme.{0}} (p : C ⟶ Spec (.of K)) (q : D ⟶ Spec (.of K))
    [PrestableFamily p] [PrestableFamily q]
    (i : C ⟶ D) (hi : i ≫ q = p)
    (x : C) (hx : ∃ v ∈ irreducibleComponents C, IsGenericPoint x v)
    (e : (C.fromSpecResidueField x).normalization ≅
      (D.fromSpecResidueField (i x)).normalization)
    (he : e.hom ≫ (D.fromSpecResidueField (i x)).fromNormalization =
      (C.fromSpecResidueField x).fromNormalization ≫ i) (L : InvertibleSheaf D) :
    let f := C.fromSpecResidueField x
    let g := D.fromSpecResidueField (i x)
    letI : f.normalization.Over (Spec (.of K)) := ⟨f.fromNormalization ≫ p⟩
    letI : g.normalization.Over (Spec (.of K)) := ⟨g.fromNormalization ≫ q⟩
    ((InvertibleSheaf.pullback f.fromNormalization).obj
      ((InvertibleSheaf.pullback i).obj L)).eulerDegree K =
    ((InvertibleSheaf.pullback g.fromNormalization).obj L).eulerDegree K := by
  letI : C.Over (Spec (.of K)) := ⟨p⟩
  letI : D.Over (Spec (.of K)) := ⟨q⟩
  letI : (C.fromSpecResidueField x).normalization.Over (Spec (.of K)) :=
    ⟨(C.fromSpecResidueField x).fromNormalization ≫ p⟩
  letI : (D.fromSpecResidueField (i x)).normalization.Over (Spec (.of K)) :=
    ⟨(D.fromSpecResidueField (i x)).fromNormalization ≫ q⟩
  have heOver : e.hom.IsOver (Spec (.of K)) := ⟨by
    show e.hom ≫ ((D.fromSpecResidueField (i x)).fromNormalization ≫ q) =
      (C.fromSpecResidueField x).fromNormalization ≫ p
    rw [← Category.assoc, he, Category.assoc, hi]⟩
  have comp : ∀ {A B W : Scheme.{0}} [A.Over (Spec (.of K))] [B.Over (Spec (.of K))]
      [W.Over (Spec (.of K))] (u : A ⟶ B) (v : B ⟶ W) (M : InvertibleSheaf W),
      ((InvertibleSheaf.pullback u).obj
        ((InvertibleSheaf.pullback v).obj M)).eulerDegree K =
        ((InvertibleSheaf.pullback (u ≫ v)).obj M).eulerDegree K := by
    intro A B W _ _ _ u v M
    let Lf := (InvertibleSheaf.pullback v).obj M
    let Lif := (InvertibleSheaf.pullback u).obj Lf
    let Lc := (InvertibleSheaf.pullback (u ≫ v)).obj M
    calc Lif.eulerDegree K
        = LineBundleClass.eulerDegree K (LineBundleClass.mk Lif) :=
          (LineBundleClass.eulerDegree_mk K Lif).symm
      _ = LineBundleClass.eulerDegree K
            (LineBundleClass.pullback u
              (LineBundleClass.pullback v (LineBundleClass.mk M))) := by
          rw [show LineBundleClass.mk Lif =
              LineBundleClass.pullback u (LineBundleClass.mk Lf) from
            (LineBundleClass.pullback_mk u Lf).symm,
            show LineBundleClass.mk Lf =
              LineBundleClass.pullback v (LineBundleClass.mk M) from
            (LineBundleClass.pullback_mk v M).symm]
      _ = LineBundleClass.eulerDegree K
            (LineBundleClass.pullback (u ≫ v) (LineBundleClass.mk M)) := by
          rw [LineBundleClass.pullback_comp u v]
      _ = LineBundleClass.eulerDegree K (LineBundleClass.mk Lc) := by
          rw [LineBundleClass.pullback_mk]
      _ = Lc.eulerDegree K := LineBundleClass.eulerDegree_mk K Lc
  have isoInvA : ∀ {A B : Scheme.{0}} (e' : A ≅ B) [A.Over (Spec (.of K))]
      [B.Over (Spec (.of K))] [e'.hom.IsOver (Spec (.of K))] (M : InvertibleSheaf B),
      ((InvertibleSheaf.pullback e'.hom).obj M).eulerDegree K = M.eulerDegree K := by
    intro A B e' _ _ _ M
    rw [InvertibleSheaf.eulerDegree_def, InvertibleSheaf.eulerDegree_def]
    congr 1
    · rw [InvertibleSheaf.pullback_obj_obj]
      exact e'.hom.eulerCharBelow_pullback_of_isIso K M.obj 2
    · calc Scheme.Modules.eulerCharBelow K A (InvertibleSheaf.trivial A).obj 2
          = Scheme.Modules.eulerCharBelow K A
              ((Scheme.Modules.pullback e'.hom).obj (InvertibleSheaf.trivial B).obj) 2 :=
            Scheme.Modules.eulerCharBelow_congr K
              (InvertibleSheaf.pullbackTrivialObjIso e'.hom).symm 2
        _ = Scheme.Modules.eulerCharBelow K B (InvertibleSheaf.trivial B).obj 2 :=
            e'.hom.eulerCharBelow_pullback_of_isIso K _ 2
  show ((InvertibleSheaf.pullback (C.fromSpecResidueField x).fromNormalization).obj
      ((InvertibleSheaf.pullback i).obj L)).eulerDegree K =
    ((InvertibleSheaf.pullback (D.fromSpecResidueField (i x)).fromNormalization).obj L).eulerDegree K
  calc ((InvertibleSheaf.pullback (C.fromSpecResidueField x).fromNormalization).obj
        ((InvertibleSheaf.pullback i).obj L)).eulerDegree K
      = ((InvertibleSheaf.pullback
          ((C.fromSpecResidueField x).fromNormalization ≫ i)).obj L).eulerDegree K :=
        comp _ _ _
    _ = ((InvertibleSheaf.pullback
          (e.hom ≫ (D.fromSpecResidueField (i x)).fromNormalization)).obj L).eulerDegree K := by
        rw [he]
    _ = ((InvertibleSheaf.pullback e.hom).obj
          ((InvertibleSheaf.pullback
            (D.fromSpecResidueField (i x)).fromNormalization).obj L)).eulerDegree K :=
        (comp _ _ _).symm
    _ = ((InvertibleSheaf.pullback
          (D.fromSpecResidueField (i x)).fromNormalization).obj L).eulerDegree K :=
        isoInvA e _

end HodgeAtoms
