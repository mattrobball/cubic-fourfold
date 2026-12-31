module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward

public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

/-- The isomorphism of presheaf scalar-extension tensor maps is unchanged after
forgetting commutative-ring coefficients to ring coefficients. -/
@[blueprint "sheaf_scalar_extension_presheaf_delta_transport"]
theorem sheafScalarExtensionPresheafDeltaTransport
    {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R' S : Sheaf K CommRingCat.{w})
    (M N : SheafOfModules.{w} (ringCatSheaf R'))
    (α' : R' ⟶ S)
    (hpre :
      let adj := PresheafOfModulesOfCommRing.pullbackPushforwardAdjunction
        (F := 𝟭 D) (R := S.obj) (S := R'.obj) α'.hom
      letI := adj.leftAdjointOplaxMonoidal
      IsIso (Functor.OplaxMonoidal.δ
        (PresheafOfModulesOfCommRing.pullback (F := 𝟭 D) (R := S.obj) (S := R'.obj)
          α'.hom) M.val N.val)) :
    let aS := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf S).obj)
    let adj := PresheafOfModulesOfCommRing.pullbackPushforwardAdjunction
      (F := 𝟭 D) (R := S.obj) (S := R'.obj) α'.hom
    letI := adj.leftAdjointOplaxMonoidal
    IsIso (aS.map
      (Functor.OplaxMonoidal.δ
        (PresheafOfModulesOfCommRing.pullback (F := 𝟭 D) (R := S.obj) (S := R'.obj)
          α'.hom) M.val N.val)) := by
  let adj := PresheafOfModulesOfCommRing.pullbackPushforwardAdjunction
    (F := 𝟭 D) (R := S.obj) (S := R'.obj) α'.hom
  letI := adj.leftAdjointOplaxMonoidal
  exact Functor.map_isIso _ _

end CategoryTheory.Sheaf

