module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_family_over_test

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_prefix_e
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_prefix_i
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_diagrams

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite TopologicalSpace
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Scheme.Modules
open scoped Bicategory Pseudofunctor.StrongTrans MonObj MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

attribute [local irreducible] stackActionQuotientSlicePresentation
theorem contact_overlap_dual_frame
    (X : SmoothProjectiveComplexVariety) (act : ModObj (T₀).X X.over)
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint X.over))
    (L : InvertibleSheaf X.over.left)
    (lin : @CoherentLinearizationGeneral S (T₀).X inferInstance X.over.left X.over.hom act
      L.obj) :
    let a₀ := act
    let lifted : ModObj (T).X X.over := Mod.scalarRestriction contactTorusTransport.hom.hom X.over
    let hT : IsSplitTorusOver T :=
      ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X₀ := stableMapEquivariantChowStack X T hT (n+1) β (𝟙 T)
    let Q := (stackActionQuotient T X₀.stack X₀.action).X
    let Z := schemeActionEquivariantChowStack T X.over (𝟙 T)
    let evQ := stackActionQuotientMap T X₀.stack Z.stack X₀.action Z.action
      (stableMapChowEvaluation X T hT (n+1) β (𝟙 T) (Fin.last n))
    ∀ B : StackFiniteLocallyFreeModule (stackActionQuotient T Z.stack Z.action).X,
      ContactTargetChart contactTorusTransport X.over L lin B →
    let H := stackActionQuotientSlicePresentation T X₀.stack X₀.action
    let W := sliceExtensionTotalComparison H.1 ⋙ H.2.val.functor
    ∀ y : Q.toSchPseudofunctor.CoGrothendieck,
      let v := W.obj y
      ∀ (r : v.base.base ⟶ ((torsorTotalSpace T).obj v.base).X), r ≫ v.base.fiber.π = 𝟙 _ →
      let z := coherentEquivariantMap_at T X₀.action ((torsorTotalSpace T).obj v.base)
        v.base.base r v.fiber
      ∀ (P : PointedPrestableFamily y.base (n+1)) (f : P.total ⟶ X.over.left),
        HEq P z.obj.of.obj.curve →
        HEq f (z.obj.of.obj.map ≫ Limits.pullback.fst X.over.hom v.base.base.hom) →
        ∀ (Ω : P.total.Opens) (s : y.base ⟶ Ω.toScheme), s ≫ Ω.ι = P.marking (Fin.last n) →
      let N := stackFiniteLocallyFree_pullback evQ.left B

      letI : ModObj (T₀).X (Over.mk X.over.hom) := act
      let k := (Over.forget S).map (contactTorusTransport.hom.hom ▷ Over.mk X.over.hom)
      let x := (ModObj.smul (M := (T₀).X) (X := X.over)).left
      let z' := (CartesianMonoidalCategory.snd (T₀).X X.over).left
      let x' := (ModObj.smul (M := (T).X) (X := X.over)).left
      let z'' := (CartesianMonoidalCategory.snd (T).X X.over).left
  ∃ (hx : x' = k ≫ x) (hz : z'' = k ≫ z')
    (d : (pullback s).obj ((pullback (Ω.ι ≫ f)).obj L.obj) ≅ (N.pullback y).obj),
    let j := (pullbackCongr hx).app L.obj ≪≫ (pullbackComp k x).symm.app L.obj ≪≫
      (pullback k).mapIso lin.pullbackIso ≪≫ (pullbackComp k z').app L.obj ≪≫
      (pullbackCongr hz).symm.app L.obj
    ∀ (w : Q.toSchPseudofunctor.CoGrothendieck) (a b : w ⟶ y),
    ∀ (V : Scheme.{0}) (t : w.base ⟶ V) (p q : V ⟶ Ω.toScheme)
      (ha : t ≫ p = a.base ≫ s) (hb : t ≫ q = b.base ≫ s),
      ContactSectionChange X.over X₀.stack X₀.action y r w a b V t (p ≫ Ω.ι ≫ f) (q ≫ Ω.ι ≫ f) →
      ∃ (u : V ⟶ ((T).X ⊗ X.over).left)
        (hp : u ≫ x' = p ≫ Ω.ι ≫ f) (hq : u ≫ z'' = q ≫ Ω.ι ≫ f),
        (pullback a.base).map d.hom ≫ (contactTransIso N a).hom =
          (contactAlongMark s t ha hb (contactAlongMark (Ω.ι ≫ f) u hp hq j)).hom ≫
            (pullback b.base).map d.hom ≫ (contactTransIso N b).hom := by
  intro a₀ lifted hT X₀ Q Z evQ B hB H W y v r hr z P f hP hf Ω s hs N
  let χ₀ := (actionQuotientUnderlyingTestMarking T X₀.stack X₀.action).val
  let QZ := stackActionQuotient T Z.stack Z.action
  let HZ := stackActionQuotientSlicePresentation T Z.stack Z.action
  let WZ := sliceExtensionTotalComparison HZ.1 ⋙ HZ.2.val.functor
  let χ := (actionQuotientUnderlyingTestMarking T Z.stack Z.action).val
  let rep := schemeActionEquivariantChowStack_stack_val T X.over (𝟙 T)
  refine Exists.elim (contactFrame_prefix_e X act n β) fun e he => ?_
  refine Exists.elim (contactFrame_prefix_i X act n β e) fun i hi => ?_
  exact contactFrame_diagrams (Q := Q) (QZ := QZ.X) X act n β L lin W WZ χ₀ χ
    (fun w => ⟨_, (actionQuotientUnderlyingTestMarking T X₀.stack X₀.action).property w⟩)
    (fun w => ⟨_, (actionQuotientUnderlyingTestMarking T Z.stack Z.action).property w⟩)
    evQ.left e i hi he rep B hB y r hr P f hP hf Ω s hs

end HodgeAtoms
