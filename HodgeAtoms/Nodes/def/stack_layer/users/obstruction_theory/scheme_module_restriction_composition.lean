module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction.api
import TauCeti.AlgebraicGeometry.Sites.Big.Module

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a chain of scheme maps, TauCeti's big-site restriction maps on global sections
compose along the composite morphism over the base. -/
@[blueprint "def.stack_layer.users.obstruction_theory.scheme_module_restriction_composition"]
theorem schemeModuleRestrictionComposition {A B C Z : Scheme.{u}}
    (g : B ⟶ A) (f : C ⟶ B) (hcomp : C ⟶ A)
    (pA : A ⟶ Z) (pB : B ⟶ Z) (pC : C ⟶ Z)
    (hg : g ≫ pA = pB) (hf : f ≫ pB = pC)
    (hcompBase : hcomp ≫ pA = pC) (hcompEq : hcomp = f ≫ g)
    (N : Z.Modules) :
    ∀ s : ((Scheme.Modules.pullback pA).obj N).presheaf.obj (Opposite.op ⊤),
      Scheme.Modules.bigSectionsRestrict N
          (Over.homMk (U := Over.mk pC) (V := Over.mk pA) hcomp hcompBase) s =
        Scheme.Modules.bigSectionsRestrict N
          (Over.homMk (U := Over.mk pC) (V := Over.mk pB) f hf)
          (Scheme.Modules.bigSectionsRestrict N
            (Over.homMk (U := Over.mk pB) (V := Over.mk pA) g hg) s) := by
  subst hcompEq
  intro s
  have hOver : (Over.homMk (U := Over.mk pC) (V := Over.mk pB) f hf) ≫
        (Over.homMk (U := Over.mk pB) (V := Over.mk pA) g hg) =
      Over.homMk (U := Over.mk pC) (V := Over.mk pA) (f ≫ g) hcompBase :=
    (Over.homMk_comp (U := Over.mk pC) (V := Over.mk pB) (W := Over.mk pA) f g hf hg).symm
  have hcomp' := Scheme.Modules.bigSectionsRestrict_comp N
    (Over.homMk (U := Over.mk pC) (V := Over.mk pB) f hf)
    (Over.homMk (U := Over.mk pB) (V := Over.mk pA) g hg) s
  rw [hOver] at hcomp'
  exact hcomp'

end HodgeAtoms.Stack
