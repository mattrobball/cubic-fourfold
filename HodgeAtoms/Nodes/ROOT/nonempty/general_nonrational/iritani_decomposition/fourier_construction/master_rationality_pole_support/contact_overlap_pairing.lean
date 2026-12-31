module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_family_over_test

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_overlap_dual_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactPairLaw_target

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite TopologicalSpace
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Scheme.Modules
open scoped MonObj MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

theorem contact_overlap_pairing
    (X : SmoothProjectiveComplexVariety) (act : ModObj (T₀).X X.over)
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint X.over))
    (D : X.over.left.IdealSheafData) (hD : D.IsEffectiveCartier)
    (lin : @CoherentLinearizationGeneral S (T₀).X inferInstance X.over.left X.over.hom act
      hD.toInvertibleSheaf.dual.obj)
    (hlin : ContactCartierLinearization X.over.hom act D hD lin) :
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
      ContactTargetChart contactTorusTransport X.over hD.toInvertibleSheaf.dual lin B →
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
      let A := (pullback (Ω.ι ≫ f)).obj D.sheaf
      let m := (pullback (Ω.ι ≫ f)).map D.sheafι ≫ (pullbackObjUnitIso (Ω.ι ≫ f)).hom
  ∃ (e : 𝟙_ y.base.Modules ≅ (N.pullback y).obj ⊗ (pullback s).obj A),
    ∀ (w : Q.toSchPseudofunctor.CoGrothendieck) (a b : w ⟶ y),
    ∀ (V : Scheme.{0}) (t : w.base ⟶ V) (p q : V ⟶ Ω.toScheme)
      (ha : t ≫ p = a.base ≫ s) (hb : t ≫ q = b.base ≫ s),
      ContactSectionChange X.over X₀.stack X₀.action y r w a b V t (p ≫ Ω.ι ≫ f) (q ≫ Ω.ι ≫ f) →
      ∃ (i : (pullback p).obj A ≅ (pullback q).obj A),
      i.hom ≫ (pullback q).map m ≫ (pullbackObjUnitIso q).hom =
        (pullback p).map m ≫ (pullbackObjUnitIso p).hom ∧
      (pullbackObjUnitIso a.base).inv ≫ (pullback a.base).map e.hom ≫
        Functor.OplaxMonoidal.δ (pullback a.base) (N.pullback y).obj ((pullback s).obj A) ≫
          ((contactTransIso N a).hom ⊗ₘ (contactAlongMark s t ha hb i).hom) =
      (pullbackObjUnitIso b.base).inv ≫ (pullback b.base).map e.hom ≫
        Functor.OplaxMonoidal.δ (pullback b.base) (N.pullback y).obj ((pullback s).obj A) ≫
          ((contactTransIso N b).hom ⊗ₘ 𝟙 _) := by
  intro a₀ lifted hT X₀ Q Z evQ B hB H W y v r hr z P f hP hf Ω s hs N A m
  letI : ModObj (T₀).X (Over.mk X.over.hom) := act
  let L := hD.toInvertibleSheaf
  obtain ⟨hx, hz, d, hd⟩ := contact_overlap_dual_frame X act n β L.dual lin B hB y r hr P f hP hf Ω s hs
  obtain ⟨linI, hi, he⟩ := hlin.2
  let x := (ModObj.smul (M := (T₀).X) (X := X.over)).left
  let z' := (CartesianMonoidalCategory.snd (T₀).X X.over).left
  let k := (Over.forget S).map (contactTorusTransport.hom.hom ▷ Over.mk X.over.hom)
  have hd' := contactPairEval_dual L x z' linI.pullbackIso lin.pullbackIso he
  obtain ⟨e, i, h⟩ := contactPairLaw_ideal x z' L hD.toInvertibleSheaf_obj D.sheafι
    lin.pullbackIso linI.pullbackIso hi hd'
  obtain ⟨i', h'⟩ := contactPairLaw_restrict x z' k _ _ hx hz e D.sheafι h
  refine ⟨contactPairPull (pullback s) (contactPairPull (pullback (Ω.ι ≫ f)) e) ≪≫
    (d ⊗ᵢ Iso.refl ((pullback s).obj A)), ?_⟩
  intro w a b V t p q ha hb hc
  obtain ⟨u, hp, hq, hu⟩ := hd w a b V t p q ha hb hc
  exact contactPairLaw_alongMark (Ω.ι ≫ f) s t u ha hb hp hq e D.sheafι h' d
    (contactTransIso N a) (contactTransIso N b) hu

end HodgeAtoms
