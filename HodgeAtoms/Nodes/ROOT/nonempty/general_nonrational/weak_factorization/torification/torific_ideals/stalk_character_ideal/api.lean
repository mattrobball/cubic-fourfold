module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.stalk_character_ideal
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.stalk_character_ideal

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

variable {K : Type} [Field K] [_root_.IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- A closed-point character ideal is the span of the stabilizer's weight-`c` germs. -/
theorem torificStalkCharacterIdeal_eq_span {V : Scheme} (v : V ⟶ 𝐒) [LocallyOfFiniteType v]
    [ModObj 𝐆 (Over.mk v)] (p : closedPoints V) (c : ℤ) :
    torificStalkCharacterIdeal v p c =
      Ideal.span {f : V.presheaf.stalk p.val |
        letI := ClosedPointAction.action v
        ∀ t (ht : t ∈ MulAction.stabilizer Kˣ p),
          let ht' : (ClosedPointAction.translation v t).hom.left p.val = p.val :=
            (ClosedPointAction.translation_apply v t p).symm.trans (congrArg Subtype.val ht)
          ((eqToHom (congrArg V.presheaf.stalk ht'.symm) ≫
            (ClosedPointAction.translation v t).hom.left.stalkMap p.val) :
            V.presheaf.stalk p.val ⟶ V.presheaf.stalk p.val) f =
            v.stalkMap p.val
              ((letI : Algebra K (𝐒.presheaf.stalk (v p.val)) :=
                StructureSheaf.stalkAlgebra K (v p.val)
                algebraMap K (𝐒.presheaf.stalk (v p.val)) ((t ^ c : Kˣ) : K))) * f} := by rfl

end HodgeAtoms
