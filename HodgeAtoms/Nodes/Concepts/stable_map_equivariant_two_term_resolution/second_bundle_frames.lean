module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.second_bundle
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.second_frame_scheme

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Bicategory
namespace HodgeAtoms.Stack

/-- The frames of the second bundle on the pullbacks of a family of stable maps of degree `d` over
`Q` are represented by a scheme affine over `Q`. -/
theorem exists_affine_scheme_of_secondBundle_frames {R : Type} [CommRing R]
    {Y : Over (Spec (CommRingCat.of R))} {H : InvertibleSheaf Y.left}
    {hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (CommRingCat.of R)),
      letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
      HodgeAtoms.IsVeryAmple K (Limits.pullback Y.hom s)
        ((InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H)}
    {n d : ℕ} {hd : 3 ≤ 3 * d + n} (pol : StableMapPolarizationData Y H hH n d hd)
    (s r : ℕ)
    [(stableMapPolarizationDegreeProperty Y H n d).IsClosedUnderMapObj]
    {Q : Over (Spec (CommRingCat.of R))}
    (X : (stableMapPolarizationDegreeProperty Y H n d).fullsubcategory.obj ⟨op Q⟩) :
    let F := (stableMapPolarizationDegreeProperty Y H n d).fullsubcategory
    let A := (secondBundle pol s r).frames (isBaseChangeOn_secondBundle pol s r)
      (ULift.{0} (Fin (r * (s * (3 * d + n - 2 + d)) + 1 + n)))
    ∃ (U : Over (Spec (CommRingCat.of R))) (b : U ⟶ Q) (_ : IsAffineHom b.left)
      (ψ : A.Fr U ((F.map b.op.toLoc).toFunctor.obj X)),
      ∀ (T : Over (Spec (CommRingCat.of R))) (p : T ⟶ Q)
        (β : A.Fr T ((F.map p.op.toLoc).toFunctor.obj X)),
        ∃! l : T ⟶ U, ∃ h : l ≫ b = p,
          A.push ((F.mapComp' b.op.toLoc l.op.toLoc p.op.toLoc
            (by subst h; rfl)).inv.toNatTrans.app X) (A.pull l ψ) = β :=
  (secondBundle pol s r).exists_affine_scheme_of_frames (isBaseChangeOn_secondBundle pol s r) _ X
    fun t => exists_open_free_of_rank _ _
      (rank_secondBundle pol s r X.obj.obj X.obj.property (fun K _ _ s => X.property K s)) t

end HodgeAtoms.Stack
