module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_differential.square.api
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "ε" => etaleZariskiRingedToposMorphism
local notation "S" => Spec (CommRingCat.of ℂ)
open CategoryTheory.Sheaf TopologicalSpace
local notation "ηg" g:arg => inducedEtaleRingedToposMorphism (schemeStackMap g)
  (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj _)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj _))
local notation "Zg" g:arg => zariskiLiftedRingedToposMorphism.{0,1} g
local notation "under" R:arg => (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose _ (forget AddCommGrpCat.{1}))

/-- The underlying direct image of a composite is computed by applying the
geometric direct image after the first map. -/
theorem bigJFixed_direct_section {X : Scheme.{0}}
    {A : SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0,1} X).1)}
    {N P : SheafOfModules.{1} (ringCatSheaf (SmallRing X))}
    (t : A ⟶ (moduleDirectImage (ε X)).obj N) (m : N ⟶ P) :
    let L := under (zariskiLiftedCommRingSheaf.{0,1} X).1
    let W := under (SmallRing X)
    let i := (eqToIso (moduleDirectImage_comp_underlying (ε X))).hom
    L.map (t ≫ (moduleDirectImage (ε X)).map m) ≫ i.app P =
      L.map t ≫ i.app N ≫ (ε X).geometric.R.map (W.map m) := by
  intro L W i
  rw [L.map_comp, Category.assoc]
  exact congrArg (fun j => L.map t ≫ j) (i.naturality m)

/-- Evaluate the direct image of the native comparison on a lifted section. -/
theorem bigJFixed_section_left {X : Scheme.{0}} (g : X ⟶ X) (M : X.Modules)
    (N : SheafOfModules.{1} (ringCatSheaf (SmallRing X)))
    (t : (nativeZariskiModuleLift X).obj M ⟶ (moduleDirectImage (ε X)).obj N)
    (c : M ⟶ (Scheme.Modules.pushforward g).obj M)
    (U : X.Opens) (s : M.val.obj (op U)) :
    let L := under (zariskiLiftedCommRingSheaf.{0,1} X).1
    let R := ringCatSheaf (zariskiLiftedCommRingSheaf.{0,1} X).1
    let J := PresheafOfModules.sheafificationAdjunction.{1} (𝟙 R.obj)
    let b := J.homEquiv ((nativeZariskiPresheafLift X).obj M) ((moduleDirectImage (ε X)).obj N) t
    let V := op (AsSmall.equiv.functor.obj U)
    let V' := op (AsSmall.equiv.functor.obj ((Opens.map g.base).obj U))
    b.app V' (ULift.up (c.app U s)) =
      (L.map (((nativeZariskiModuleLift X).map c ≫ (nativeZariskiModuleLift_pushforward g).choose.hom.app M) ≫
        (moduleDirectImage (Zg g)).map t) ≫
        (eqToIso (moduleDirectImage_comp_underlying (Zg g))).hom.app ((moduleDirectImage (ε X)).obj N) ≫
        (Zg g).geometric.R.map ((eqToIso (moduleDirectImage_comp_underlying (ε X))).hom.app N)).hom.app V
          ((J.unit.app ((nativeZariskiPresheafLift X).obj M)).app V (ULift.up s)) := by
  intro L R J b V V'
  have h0 := nativeZariskiModuleLift_pushforward_map_app g M M c V (ULift.up s)
  dsimp only at h0
  have hx : ((nativeZariskiPresheafLift X).map c).app V (ULift.up s) = ULift.up (c.app U s) := by
    rfl
  have ht := congrArg (fun z => t.val.app V' z) h0.symm
  refine Eq.trans ?_ (ht.trans ?_)
  · dsimp only [b, Adjunction.homEquiv_apply]
    rw [hx]
    rfl
  · rfl

/-- Evaluate the direct image of the etale comparison on a lifted section. -/
theorem bigJFixed_section_right {X : Scheme.{0}} (g : X ⟶ X) (M : X.Modules)
    (N : SheafOfModules.{1} (ringCatSheaf (SmallRing X)))
    (t : (nativeZariskiModuleLift X).obj M ⟶ (moduleDirectImage (ε X)).obj N)
    (m : N ⟶ (moduleDirectImage (ηg g)).obj N)
    (U : X.Opens) (s : M.val.obj (op U)) :
    let W := under (SmallRing X)
    let L := under (zariskiLiftedCommRingSheaf.{0,1} X).1
    let R := ringCatSheaf (zariskiLiftedCommRingSheaf.{0,1} X).1
    let J := PresheafOfModules.sheafificationAdjunction.{1} (𝟙 R.obj)
    let b := J.homEquiv ((nativeZariskiPresheafLift X).obj M) ((moduleDirectImage (ε X)).obj N) t
    let V := op (AsSmall.equiv.functor.obj U)
    ((L.map (t ≫ (moduleDirectImage (ε X)).map m) ≫
        (eqToIso (moduleDirectImage_comp_underlying (ε X))).hom.app ((moduleDirectImage (ηg g)).obj N) ≫
        (ε X).geometric.R.map ((eqToIso (moduleDirectImage_comp_underlying (ηg g))).hom.app N) ≫
        (schemeEtaleZariskiRingedSquare g).choose.toGeometricIso.beta.inv.app (W.obj N)).hom.app V
          ((J.unit.app ((nativeZariskiPresheafLift X).obj M)).app V (ULift.up s))) =
      ((schemeEtaleZariskiRingedSquare g).choose.toGeometricIso.beta.inv.app (W.obj N)).hom.app V
        (((ε X).geometric.R.map ((eqToIso (moduleDirectImage_comp_underlying (ηg g))).hom.app N)).hom.app V
          (((ε X).geometric.R.map (W.map m)).hom.app V (b.app V (ULift.up s)))) := by
  have hd := bigJFixed_direct_section (X := X) t m
  dsimp only at hd ⊢
  rw [← Category.assoc _ ((eqToIso (moduleDirectImage_comp_underlying (ε X))).hom.app
    ((moduleDirectImage (ηg g)).obj N)), hd]
  rfl

end HodgeAtoms
