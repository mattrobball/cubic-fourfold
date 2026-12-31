module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.slice_comparison_square.horizontal
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.slice_comparison_square.horizontal.api
public section
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite
namespace HodgeAtoms.Stack
universe u
variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
set_option quotPrecheck false
local notation "rep(" J "," B ")" => (presheafToSheaf J (Type _)).obj (yoneda.obj B)
open TauCeti.SheafOfModules (ringCatSheaf)
local notation "δ(" J "," U ")" =>
  (((sheafificationAdjunction J (Type _)).unit.app (yoneda.obj U)).app (op U) (𝟙 U))
local notation "sec(" U "," X "," p "," e "," Y ")" =>
  (markedSliceValue U X p Y ≫ (e).inv.app X)

set_option backward.isDefEq.respectTransparency false in
/-- A pasted comparison over the global site descends to the two slice morphisms if the
global comparison identifies the reindexed chart points. -/
@[blueprint "HodgeAtoms.Stack.markedSliceComparisonSquare"]
theorem markedSliceComparisonSquare
    {C' D' : Type (u+1)} [SmallCategory C'] [SmallCategory D']
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    {U : C} {V : D} {U' : C'} {V' : D'}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasSheafify (J.over U) AddCommGrpCat.{u + 1}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R : Sheaf J CommRingCat.{u+1}} {T : Sheaf K CommRingCat.{u+1}}
    {R' : Sheaf J' CommRingCat.{u+1}} {T' : Sheaf K' CommRingCat.{u+1}}
    (v : RingedToposMorphism R T) (v' : RingedToposMorphism R' T')
    (f : RingedToposMorphism R R') (φ : RingedToposMorphism T T')
    (s : RingedToposMorphism.Iso (f.comp v') (v.comp φ))
    (r : RingedToposMorphism R (R.over U)) (r' : RingedToposMorphism R' (R'.over U'))
    (l : RingedToposMorphism T (T.over V)) (l' : RingedToposMorphism T' (T'.over V'))
    (e : r.geometric.L ≅ J.overPullback (Type (u+1)) U)
    (e' : r'.geometric.L ≅ J'.overPullback (Type (u+1)) U')
    (d : l.geometric.L ≅ K.overPullback (Type (u+1)) V)
    (d' : l'.geometric.L ≅ K'.overPullback (Type (u+1)) V')
    (ρ : modulePullback R (R.over U) r ≅ SheafOfModules.overFunctor (ringCatSheaf R) U)
    (hn : isNormalizedSliceRestriction R U r e ρ)
    (w : RingedToposMorphism (R.over U) (T.over V))
    (w' : RingedToposMorphism (R'.over U') (T'.over V'))
    (h : RingedToposMorphism (R.over U) (R'.over U'))
    (g : RingedToposMorphism (T.over V) (T'.over V'))
    (c : RingedToposMorphism.Iso (r.comp w) (v.comp l))
    (c' : RingedToposMorphism.Iso (r'.comp w') (v'.comp l'))
    (i : RingedToposMorphism.Iso (f.comp r') (r.comp h))
    (j : RingedToposMorphism.Iso (φ.comp l') (l.comp g))
    (a : RingedToposMorphism.Iso (r.comp (w.comp g)) (r.comp (h.comp w')))
    (ha : ∀ X, a.toGeometricIso.alpha.hom.app X ≫
      w'.geometric.L.map (i.toGeometricIso.alpha.inv.app X) ≫
      c'.toGeometricIso.alpha.hom.app (f.geometric.L.obj X) =
      g.geometric.L.map (c.toGeometricIso.alpha.hom.app X) ≫
      j.toGeometricIso.alpha.inv.app (v.geometric.L.obj X) ≫
      l'.geometric.L.map (s.toGeometricIso.alpha.inv.app X))
    (P : (v.geometric.L.obj rep(J,U)).obj.obj (op V))
    (P' : (v'.geometric.L.obj rep(J',U')).obj.obj (op V'))
    (k : rep(J',U') ⟶ f.geometric.L.obj rep(J,U))
    (hv : ∀ Y, w.geometric.L.map sec(U,rep(J,U),δ(J,U),e,Y) ≫
        c.toGeometricIso.alpha.hom.app rep(J,U) =
      sec(V,v.geometric.L.obj rep(J,U),P,d,w.geometric.L.obj Y))
    (hv' : ∀ Y, w'.geometric.L.map sec(U',rep(J',U'),δ(J',U'),e',Y) ≫
        c'.toGeometricIso.alpha.hom.app rep(J',U') =
      sec(V',v'.geometric.L.obj rep(J',U'),P',d',w'.geometric.L.obj Y))
    (hf : ∀ Y, h.geometric.L.map sec(U,rep(J,U),δ(J,U),e,Y) ≫
        i.toGeometricIso.alpha.inv.app rep(J,U) =
      sec(U',f.geometric.L.obj rep(J,U),k.hom.app (op U') δ(J',U'),e',h.geometric.L.obj Y))
    (hg : ∀ Y, g.geometric.L.map sec(V,v.geometric.L.obj rep(J,U),P,d,Y) ≫
        j.toGeometricIso.alpha.inv.app (v.geometric.L.obj rep(J,U)) =
      sec(V',φ.geometric.L.obj (v.geometric.L.obj rep(J,U)),
        (s.toGeometricIso.alpha.hom.app rep(J,U)).hom.app (op V')
          ((v'.geometric.L.map k).hom.app (op V') P'),d',g.geometric.L.obj Y)) :
    ∃ b : RingedToposMorphism.Iso (w.comp g) (h.comp w'), ∀ X,
      b.toGeometricIso.alpha.hom.app (r.geometric.L.obj X) =
        a.toGeometricIso.alpha.hom.app X := by
  let X := rep(J,U)
  let Y := ⊤_ (Sheaf (J.over U) (Type (u+1)))
  let t := sec(U,X,δ(J,U),e,Y)
  have : PreservesFiniteLimits (w.comp g).geometric.L := (w.comp g).geometric.preservesFiniteLimits
  have : PreservesFiniteLimits (h.comp w').geometric.L := (h.comp w').geometric.preservesFiniteLimits
  let eT := (isLimitOfHasTerminalOfPreservesLimit (w.comp g).geometric.L).uniqueUpToIso
    (isLimitOfHasTerminalOfPreservesLimit (h.comp w').geometric.L)
  refine markedSliceLift U R (T'.over V') r e ρ hn (w.comp g) (h.comp w') a eT ?_
  apply (cancel_mono (w'.geometric.L.map (i.toGeometricIso.alpha.inv.app X) ≫
      c'.toGeometricIso.alpha.hom.app (f.geometric.L.obj X))).mp
  change (g.geometric.L.map (w.geometric.L.map t) ≫ _) ≫ _ =
    (eT.hom ≫ w'.geometric.L.map (h.geometric.L.map t)) ≫ _
  erw [Category.assoc, ha, ← Category.assoc, ← Functor.map_comp, hv, ← Category.assoc, hg]
  erw [← markedSliceSectionMap, Category.assoc, ← Functor.map_comp,
    s.toGeometricIso.alpha.hom_inv_id_app, l'.geometric.L.map_id, Category.comp_id]
  erw [Category.assoc eT.hom, ← Category.assoc (w'.geometric.L.map (h.geometric.L.map t)),
    ← Functor.map_comp, hf, ← markedSliceSectionMap U' R' r' e', Functor.map_comp, Category.assoc (w'.geometric.L.map _),
    c'.toGeometricIso.alpha.hom.naturality k]
  erw [← Category.assoc (w'.geometric.L.map _), hv', markedSliceSectionMap]
  erw [← Category.assoc eT.hom, markedSliceValue_comp]
  rfl
end HodgeAtoms.Stack
