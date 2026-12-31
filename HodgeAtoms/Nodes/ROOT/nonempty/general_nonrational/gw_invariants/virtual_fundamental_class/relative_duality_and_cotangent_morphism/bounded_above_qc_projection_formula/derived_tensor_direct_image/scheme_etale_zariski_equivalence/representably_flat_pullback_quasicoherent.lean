module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.CategoryTheory.Sites.CommRingCat
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocalizedPullbackQuasicoherentOfHom
import StacksFrontier.CategoryTheory.Sites.MorphismOfSitesLimits

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- Quasi-coherence is preserved by pullback along a continuous representably flat
functor when both ring sheaves admit commutative structures. -/
@[blueprint "representably_flat_pullback_quasicoherent"]
theorem representablyFlatPullbackQuasicoherent
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K] [RepresentablyFlat F]
    {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
    {S' : Sheaf J CommRingCat.{u}} {R' : Sheaf K CommRingCat.{u}}
    (eS : (sheafCompose J (forget₂ CommRingCat.{u} RingCat.{u})).obj S' ≅ S)
    (eR : (sheafCompose K (forget₂ CommRingCat.{u} RingCat.{u})).obj R' ≅ R)
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat J K).obj R)
    [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint]
    (M : SheafOfModules.{u} S) (hM : SheafOfModules.isQuasicoherent S M) :
    SheafOfModules.isQuasicoherent R ((SheafOfModules.pullback φ).obj M) := by
  have liftRing {A : Type u} [SmallCategory A] {T : GrothendieckTopology A}
      (B : Sheaf T RingCat.{u}) (B' : Sheaf T CommRingCat.{u})
      (e : (sheafCompose T (forget₂ CommRingCat.{u} RingCat.{u})).obj B' ≅ B) :
      ∃ P : Sheaf T CommRingCat.{u}, Stacks.SheafOfModules.Tensor.ringSheaf P = B := by
    let comm (U : Aᵒᵖ) : CommRing (B.obj.obj U) :=
      { (B.obj.obj U).ring with
        mul_comm := by
          intro a b
          let g := (asIso (e.inv.hom.app U)).ringCatIsoToRingEquiv
          apply g.injective
          rw [map_mul, map_mul]
          have h : ∀ x y : B'.obj.obj U, x * y = y * x := mul_comm
          exact h (g a) (g b) }
    let P : Aᵒᵖ ⥤ CommRingCat.{u} :=
      { obj := fun U => @CommRingCat.of (B.obj.obj U) (comm U)
        map := fun f => CommRingCat.ofHom (B.obj.map f).hom
        map_id := by intro U; ext a; exact DFunLike.congr_fun (congrArg RingCat.Hom.hom (B.obj.map_id U)) a
        map_comp := by
          intro U V W f g
          ext a
          exact DFunLike.congr_fun (congrArg RingCat.Hom.hom (B.obj.map_comp f g)) a }
    exact ⟨⟨P, Presheaf.isSheaf_of_isSheaf_comp T P (forget₂ CommRingCat.{u} RingCat.{u}) B.property⟩, rfl⟩
  obtain ⟨S₀, rfl⟩ := liftRing S S' eS
  obtain ⟨R₀, rfl⟩ := liftRing R R' eR
  let X : Stacks.AlgebraicGeometry.RingedSite.{u,u,u} := { C := D, J := K, O := R₀ }
  let Y : Stacks.AlgebraicGeometry.RingedSite.{u,u,u} := { C := C, J := J, O := S₀ }
  let f : X.Hom Y :=
    { u := F
      isMorphismOfSites := (Stacks.CategoryTheory.Functor.isMorphismOfSites_of_representablyFlat F) J K
      fsharp := ⟨{
        app := fun U => CommRingCat.ofHom (φ.hom.app U).hom
        naturality := by
          intro U V i
          ext x
          exact DFunLike.congr_fun (congrArg RingCat.Hom.hom (φ.hom.naturality i)) x }⟩ }
  have hcov : K.CoversTop F.obj := by
    apply Stacks.CategoryTheory.coversTop_obj_of_forall_exists_hom
    intro V
    obtain ⟨a⟩ := (IsCofiltered.nonempty : Nonempty (StructuredArrow V F))
    exact ⟨a.right, ⟨a.hom⟩⟩
  obtain ⟨q⟩ := hM.nonempty_quasicoherentData
  have h := Stacks.Sheaves.LocalizedPullback.isQuasicoherentOnSite_pullbackTopos_of_quasicoherentData_ofHom_of_coversTop
    f hcov q
  obtain ⟨p⟩ := Stacks.SheafOfModules.nonempty_quasicoherentData_of_isQuasicoherentOnSite _ h
  exact p.isQuasicoherent

end HodgeAtoms.SchemeEtaleZariski
