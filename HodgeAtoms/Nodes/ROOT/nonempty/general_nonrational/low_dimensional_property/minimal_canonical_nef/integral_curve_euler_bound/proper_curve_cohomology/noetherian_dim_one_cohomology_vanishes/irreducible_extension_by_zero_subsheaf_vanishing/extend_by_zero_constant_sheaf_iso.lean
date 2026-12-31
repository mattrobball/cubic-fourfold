module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import TauCeti.Topology.Sheaves.ExtensionByZero
import Mathlib.CategoryTheory.Sites.LocallyBijective

public section

open CategoryTheory TopCat TopologicalSpace Opposite

universe u

namespace HodgeAtoms

/-- Extension by zero of the constant sheaf with value `A` on an open subset `W` is isomorphic to
the sheafification of the presheaf extension by zero of the restriction of the constant sheaf on
`T` to the opens below `W`. -/
@[blueprint "extend_by_zero_constant_sheaf_iso"]
theorem extendByZero_constantSheaf_iso_sheafify {T : TopCat.{u}} (W : Opens T)
    (A : AddCommGrpCat.{u}) :
    Nonempty ((W.extendByZero AddCommGrpCat.{u}).obj
        ((constantSheaf (Opens.grothendieckTopology W) AddCommGrpCat.{u}).obj A) ≅
      (presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).obj
        ((TauCeti.CategoryTheory.PresheafExtensionByZero.functor W).obj
          ((Over.forget W).op ⋙
            ((constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).obj A).obj))) := by
  let J_T := Opens.grothendieckTopology T
  let J_W := Opens.grothendieckTopology W
  let P_T : T.Presheaf AddCommGrpCat.{u} := (Functor.const (Opens T)ᵒᵖ).obj A
  let P_W : (TopCat.of W).Presheaf AddCommGrpCat.{u} := (Functor.const (Opens W)ᵒᵖ).obj A
  let C_T : T.Sheaf AddCommGrpCat.{u} := (constantSheaf J_T AddCommGrpCat.{u}).obj A
  let C_W : Sheaf J_W AddCommGrpCat.{u} := (constantSheaf J_W AddCommGrpCat.{u}).obj A
  let η_T : P_T ⟶ C_T.obj := toSheafify J_T P_T
  let F : Opens W ⥤ Opens T := W.isOpenEmbedding.isOpenMap.functor
  let φ₀ : P_W ⟶ (W.sheafRestrict.obj C_T).obj :=
    { app := fun V => η_T.app (op (F.obj V.unop))
      naturality := fun _ _ f => η_T.naturality (F.map f.unop).op }
  have hF_pre : ∀ (V : Opens W) (U : Opens T), U ≤ F.obj V →
      let U' : Opens W := ⟨Subtype.val ⁻¹' (U : Set T), U.2.preimage continuous_subtypeVal⟩
      F.obj U' = U ∧ U' ≤ V := by
    intro V U hUV
    refine ⟨Opens.ext ?_, fun x hx => ?_⟩
    · ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hy
        obtain ⟨w, _, rfl⟩ := hUV hy
        exact ⟨w, hy, rfl⟩
    · obtain ⟨w, hw, hwx⟩ := hUV hx
      exact (Subtype.ext hwx) ▸ hw
  have : Presheaf.IsLocallyInjective J_T η_T := inferInstance
  have : Presheaf.IsLocallySurjective J_T η_T := inferInstance
  have hlocinj : Presheaf.IsLocallyInjective J_W φ₀ := by
    refine ⟨fun {V} x y hxy => ?_⟩
    have hmem : Presheaf.equalizerSieve (F := P_T) x y ∈ J_T (F.obj V.unop) :=
      Presheaf.equalizerSieve_mem J_T η_T x y hxy
    rw [Opens.mem_grothendieckTopology] at hmem ⊢
    intro z hz
    have hzF : (z : T) ∈ F.obj V.unop := ⟨z, hz, rfl⟩
    obtain ⟨U, hUle, hUmem, hzU⟩ := hmem (z : T) hzF
    let U' : Opens W := ⟨Subtype.val ⁻¹' (U : Set T), U.2.preimage continuous_subtypeVal⟩
    obtain ⟨_, hU'V⟩ := hF_pre V.unop U hUle.le
    exact ⟨U', homOfLE hU'V, hUmem, hzU⟩
  have hlocsurj : Presheaf.IsLocallySurjective J_W φ₀ := by
    refine ⟨fun {V} s => ?_⟩
    let s' : C_T.obj.obj (op (F.obj V)) := s
    have hmem : Presheaf.imageSieve η_T s' ∈ J_T (F.obj V) :=
      Presheaf.imageSieve_mem J_T η_T s'
    rw [Opens.mem_grothendieckTopology] at hmem
    rw [Opens.mem_grothendieckTopology]
    intro z hz
    have hzF : (z : T) ∈ F.obj V := ⟨z, hz, rfl⟩
    obtain ⟨U, hUle, ⟨a, ha⟩, hzU⟩ := hmem (z : T) hzF
    let U' : Opens W := ⟨Subtype.val ⁻¹' (U : Set T), U.2.preimage continuous_subtypeVal⟩
    obtain ⟨hFU', hU'V⟩ := hF_pre V U hUle.le
    refine ⟨U', homOfLE hU'V, ⟨a, ?_⟩, hzU⟩
    have hnat := ConcreteCategory.congr_hom (η_T.naturality (homOfLE hFU'.le).op) a
    have hcomp : hUle.op ≫ (homOfLE hFU'.le).op = (F.map (homOfLE hU'V)).op :=
      Subsingleton.elim _ _
    change (η_T.app (op (F.obj U'))) a = (C_T.obj.map (F.map (homOfLE hU'V)).op) s'
    calc
      (η_T.app (op (F.obj U'))) a
        = (C_T.obj.map (homOfLE hFU'.le).op) ((η_T.app (op U)) a) := by
          simpa [P_T, ConcreteCategory.comp_apply] using hnat
      _ = (C_T.obj.map (homOfLE hFU'.le).op) ((C_T.obj.map hUle.op) s') := congrArg _ ha
      _ = (C_T.obj.map (hUle.op ≫ (homOfLE hFU'.le).op)) s' := by
          simp [ConcreteCategory.comp_apply]
      _ = (C_T.obj.map (F.map (homOfLE hU'V)).op) s' := by rw [hcomp]
  have hW : J_W.W φ₀ := (J_W.W_iff_isLocallyBijective φ₀).2 ⟨hlocinj, hlocsurj⟩
  have hFiso : IsIso ((presheafToSheaf J_W AddCommGrpCat.{u}).map φ₀) := (J_W.W_iff φ₀).1 hW
  let eConst : C_W ≅ W.sheafRestrict.obj C_T :=
    asIso ((presheafToSheaf J_W AddCommGrpCat.{u}).map φ₀) ≪≫
      asIso ((sheafificationAdjunction J_W AddCommGrpCat.{u}).counit.app (W.sheafRestrict.obj C_T))
  let e1 : (W.extendByZero AddCommGrpCat.{u}).obj C_W ≅
      (presheafToSheaf J_T AddCommGrpCat.{u}).obj
        ((TauCeti.CategoryTheory.PresheafExtensionByZero.functor W).obj
          ((W.sheafEquivOver.inverse.obj C_W).obj)) :=
    (W.extendByZeroIsoSheafify AddCommGrpCat.{u}).app C_W
  let e2 : W.sheafEquivOver.inverse.obj C_W ≅
      (J_T.overPullback AddCommGrpCat.{u} W).obj C_T :=
    W.sheafEquivOver.inverse.mapIso eConst ≪≫ (W.sheafRestrictSheafEquivOver.app C_T)
  let e3 : (presheafToSheaf J_T AddCommGrpCat.{u}).obj
        ((TauCeti.CategoryTheory.PresheafExtensionByZero.functor W).obj
          ((W.sheafEquivOver.inverse.obj C_W).obj)) ≅
      (presheafToSheaf J_T AddCommGrpCat.{u}).obj
        ((TauCeti.CategoryTheory.PresheafExtensionByZero.functor W).obj
          ((Over.forget W).op ⋙ C_T.obj)) :=
    (presheafToSheaf J_T AddCommGrpCat.{u}).mapIso
      ((TauCeti.CategoryTheory.PresheafExtensionByZero.functor W).mapIso
        ((sheafToPresheaf _ AddCommGrpCat.{u}).mapIso e2))
  exact ⟨e1 ≪≫ e3⟩

end HodgeAtoms
