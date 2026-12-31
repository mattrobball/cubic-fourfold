module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772
public import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.class
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.natural_iso
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- Chern operations on the mixed spaces give a homogeneous operational class for a bundle
on the action quotient. Evaluation specifies the class at every stable stage. -/
@[blueprint "equivariant_chow_chern_class"]
theorem equivariantChowChernClass_exists (X : AffineEquivariantDMStack k r)
    (E : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X) (j : ℕ) :
    ∃ c : EquivariantOperationalChowClass X (j : ℤ),
      ∀ (a : EquivariantChowTest X) (i : ℤ)
        (ha : Nonempty (GeometricPoint a.source.toStackOver.X))
        (b : EdidinGrahamStablePair (K := k) r i a.source.toStackOver.chowDimension)
        (hb : a.source.toStackOver.chowDimension - (i - (j : ℤ)) < (b.codim : ℤ)),
        let b' : EdidinGrahamStablePair (K := k) r (i - (j : ℤ)) a.source.toStackOver.chowDimension :=
          ⟨b.codim, hb, b.pair, b.classifying, b.classifies⟩
        let M := b.mixed (stackActionQuotientForget _ a.source.stack a.source.action)
        let qg := stackActionQuotientMap Tgrp a.source.stack X.stack a.source.action X.action a.hom
        let F := stackFiniteLocallyFree_pullback ((b.toQuotient (stackActionQuotientForget _ a.source.stack a.source.action)).left.vcomp qg.left) E
        let ordinary := Classical.choose (equivariantChernOperations_compatible (K := k))
        ∀ x : EquivariantChowGroup a.source i,
          c.val a (inc[a.source, i] x) =
            inc[a.source, i - (j : ℤ)] ((equivariantChowEval a.source (i - (j : ℤ)) ha b').symm
              (rationalChowReindex (by show i + (b.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) =
                  i - (j : ℤ) + (b'.pair.dimension : ℤ) - (r : ℤ)
                                       change _ = i - (j : ℤ) + (b.pair.dimension : ℤ) - (r : ℤ)
                                       omega)
                (ordinary M ((a.source.comparisons i).mixedDM b) F j
                  (i + (b.pair.dimension : ℤ) - (r : ℤ)) (equivariantChowEval a.source i ha b x)))) := by
  refine ⟨⟨chernFamily X E j, chernFamily_mem X E j⟩, fun a i ha b hb => ?_⟩
  intro b' M qg F ordinary x
  have hord := LinearMap.congr_fun
    ((Classical.choose_spec (equivariantChernOperations_compatible (K := k))).2.2.2.2
      (b.mixed (stackActionQuotientForget _ a.source.stack a.source.action))
      ((a.source.comparisons i).mixedDM b)
      (stackFiniteLocallyFree_pullback
        ((b.toQuotient (stackActionQuotientForget _ a.source.stack a.source.action)).left)
        (stackFiniteLocallyFree_pullback
          (stackActionQuotientMap Tgrp a.source.stack X.stack a.source.action X.action a.hom).left E))
      (stackFiniteLocallyFree_pullback
        (((b.toQuotient (stackActionQuotientForget _ a.source.stack a.source.action)).left.vcomp
          (stackActionQuotientMap Tgrp a.source.stack X.stack a.source.action X.action a.hom).left)) E)
      j _ ⟨stackFiniteLocallyFree_pullbackCompIso _ _ E⟩)
    (equivariantChowEval a.source i ha b x)
  refine (chernFamily_apply_lof X E j a i ha b hb x).trans ?_
  rw [stageChern_apply]
  exact congrArg _ (congrArg _ (congrArg _ hord))

/-- The operational equivariant Chern class of a bundle on the action quotient. -/
def equivariantChowChernClass (X : AffineEquivariantDMStack k r)
    (E : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X) (j : ℕ) :
    EquivariantOperationalChowClass X (j : ℤ) :=
  Classical.choose (equivariantChowChernClass_exists X E j)

end HodgeAtoms.Stack
