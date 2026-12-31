module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stable_map_polarization_data
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- If `L ⊗ A⁻¹` is trivial, then `L` is isomorphic to `A`. -/
theorem nonempty_iso_of_tensor_dual_trivial {X : Scheme.{0}} (L A : InvertibleSheaf X)
    (h : Nonempty (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual A) ≅
      InvertibleSheaf.trivial X)) :
    Nonempty (L ≅ A) := by
  obtain ⟨e⟩ := h
  let dualTensor : InvertibleSheaf.tensorProduct (InvertibleSheaf.dual A) A ≅
      InvertibleSheaf.trivial X :=
    InvertibleSheaf.tensorProductComm (InvertibleSheaf.dual A) A ≪≫
      InvertibleSheaf.tensorDualIso A
  refine ⟨(InvertibleSheaf.tensorTrivialRightIso L).symm ≪≫
    InvertibleSheaf.tensorProductCongrRight dualTensor.symm ≪≫
    (InvertibleSheaf.tensorProductAssoc L (InvertibleSheaf.dual A) A).symm ≪≫
    InvertibleSheaf.tensorProductCongrLeft e ≪≫
    InvertibleSheaf.tensorTrivialLeftIso A⟩

/-- The comparison line bundle for an arbitrary genus-zero stable-map polarization system:
the pullback of `L` along `pP`, tensored with the dual of `pol.sheaf`. -/
def comparisonSheafPol
    {Y : Over Base} {H : InvertibleSheaf Y.left}
    {hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
      letI : (pullback Y.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.hom s⟩
      IsVeryAmple K (pullback Y.hom s) ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H)}
    {n d : ℕ} {hd : 3 ≤ 3 * d + n}
    (pol : StableMapPolarizationData Y H hH n d hd)
    {S : Over Base} (F : PrestableMap (pullback.snd Y.hom S.hom) n)
    (hF : Stack.GenusZero F.curve.toBase)
    {Q : Scheme.{0}} (pP : F.curve.total ⟶ Q) (L : InvertibleSheaf Q) :
    InvertibleSheaf F.curve.total :=
  InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback pP).obj L)
    (InvertibleSheaf.dual (pol.sheaf S ⟨⟨F, hF⟩⟩))

/-- Pulling back the comparison bundle along a curve morphism gives the comparison bundle
for the pulled-back marked map. -/
noncomputable def comparisonSheafPol_pullback_map
    {Y : Over Base} {H : InvertibleSheaf Y.left}
    {hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
      letI : (pullback Y.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.hom s⟩
      IsVeryAmple K (pullback Y.hom s) ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H)}
    {n d : ℕ} {hd : 3 ≤ 3 * d + n}
    (pol : StableMapPolarizationData Y H hH n d hd)
    {S T : Over Base} (a : T ⟶ S)
    (x : MarkedMapObject Y.hom S.hom n)
    (y : MarkedMapObject Y.hom T.hom n)
    (u : y.of.obj.curve.total ⟶ x.of.obj.curve.total)
    (h_pb : IsPullback u y.of.obj.curve.toBase x.of.obj.curve.toBase a.left)
    (h_mark : ∀ i : Fin n, y.of.obj.curve.marking i ≫ u =
      a.left ≫ x.of.obj.curve.marking i)
    (h_f : u ≫ (x.of.obj.map ≫ pullback.fst _ _) =
      (y.of.obj.map ≫ pullback.fst _ _))
    {Q : Scheme.{0}} (pP : x.of.obj.curve.total ⟶ Q) (L : InvertibleSheaf Q) :
    (InvertibleSheaf.pullback u).obj
        (InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback pP).obj L)
          (InvertibleSheaf.dual (pol.sheaf S x))) ≅
      InvertibleSheaf.tensorProduct
        ((InvertibleSheaf.pullback (u ≫ pP)).obj L)
        (InvertibleSheaf.dual (pol.sheaf T y)) := by
  refine (InvertibleSheaf.pullbackTensorProductIso u ((InvertibleSheaf.pullback pP).obj L)
      (InvertibleSheaf.dual (pol.sheaf S x))) ≪≫ ?_
  refine InvertibleSheaf.tensorProductCongrLeft ?_ ≪≫
    InvertibleSheaf.tensorProductCongrRight ?_
  · exact (InvertibleSheaf.pullbackComp u pP).app L
  · exact InvertibleSheaf.pullbackDualIso u (pol.sheaf S x) ≪≫
      InvertibleSheaf.dualCongr (pol.pullbackIso a y x u h_pb h_mark h_f)

/-- If the comparison bundle of a family is trivial on a fibre, then the pulled-back `L`
is isomorphic to the pulled-back polarization sheaf. -/
theorem nonempty_pullback_iso_of_comparisonSheafPol_trivial
    {Y : Over Base} {H : InvertibleSheaf Y.left}
    {hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
      letI : (pullback Y.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.hom s⟩
      IsVeryAmple K (pullback Y.hom s) ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H)}
    {n d : ℕ} {hd : 3 ≤ 3 * d + n}
    (pol : StableMapPolarizationData Y H hH n d hd)
    {S : Over Base} (F : PrestableMap (pullback.snd Y.hom S.hom) n)
    (hF : Stack.GenusZero F.curve.toBase)
    {Q : Scheme.{0}} (pP : F.curve.total ⟶ Q) (L : InvertibleSheaf Q)
    {V : Scheme.{0}} (f : V ⟶ F.curve.total)
    (h : Nonempty ((InvertibleSheaf.pullback f).obj
      (comparisonSheafPol pol F hF pP L) ≅ InvertibleSheaf.trivial V)) :
    Nonempty (((InvertibleSheaf.pullback (f ≫ pP)).obj L) ≅
      ((InvertibleSheaf.pullback f).obj (pol.sheaf S ⟨⟨F, hF⟩⟩))) := by
  obtain ⟨e⟩ := h
  have e'' : InvertibleSheaf.tensorProduct
        ((InvertibleSheaf.pullback (f ≫ pP)).obj L)
        (InvertibleSheaf.dual ((InvertibleSheaf.pullback f).obj (pol.sheaf S ⟨⟨F, hF⟩⟩))) ≅
      InvertibleSheaf.trivial V :=
    (InvertibleSheaf.tensorProductCongrLeft ((InvertibleSheaf.pullbackComp f pP).app L).symm ≪≫
      InvertibleSheaf.tensorProductCongrRight
        ((InvertibleSheaf.pullbackDualIso f (pol.sheaf S ⟨⟨F, hF⟩⟩)).symm) ≪≫
      (InvertibleSheaf.pullbackTensorProductIso f ((InvertibleSheaf.pullback pP).obj L)
        (InvertibleSheaf.dual (pol.sheaf S ⟨⟨F, hF⟩⟩))).symm ≪≫ e)
  exact nonempty_iso_of_tensor_dual_trivial _ _ ⟨e''⟩

end HodgeAtoms.HilbertGraph
