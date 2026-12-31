module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.pullback_iso
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.laws.conormal_laws
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.laws.dual_linearization

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism `a^* N ≅ q^* N` of the normal bundle satisfies the unit law. -/
theorem equivariantNormalPullbackIso_unit {S : Scheme.{u}} {G : Over S} [GrpObj G]
    [Flat G.hom] {Z W : Over S} [ModObj G Z] [ModObj G W] (i : Z ⟶ W)
    [IsClosedImmersion i.left] [IsModHom G i]
    (hC : Scheme.Modules.isFiniteLocallyFree Z.left ((Scheme.Hom.conormal i.left).obj))
    (Ψ : (Scheme.Modules.pullback (ModObj.smul (M := G) (X := Z)).left).obj
        (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i.left).obj, hC⟩).obj ≅
      (Scheme.Modules.pullback (snd G Z).left).obj
        (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i.left).obj, hC⟩).obj)
    (hΨ : Ψ = (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ _)).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree (G ⊗ Z).left).ι.mapIso
        (equivariantNormalPullbackIso (G := G) i hC) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ _)) :
    (let N := FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i.left).obj, hC⟩
     let a := (ModObj.smul (M := G) (X := Z)).left
     let q := (snd G Z).left
     let u := ((λ_ Z).inv ≫ η[G] ▷ Z).left
     let hua : u ≫ a = 𝟙 Z.left := congrArg (fun f : (Z ⟶ Z) => f.left) (unit_smul_over (S := S) (G := G) (Z := Z))
     let huq : u ≫ q = 𝟙 Z.left := by
       show ((λ_ Z).inv ≫ η[G] ▷ Z).left ≫ (snd G Z).left = 𝟙 Z.left
       rw [← Over.comp_left]
       have h := unit_snd_over (S := S) (G := G) (Z := Z)
       exact congrArg (fun f : (Z ⟶ Z) => f.left) h
     (Scheme.Modules.pullbackId Z.left).inv.app N.obj ≫
       (Scheme.Modules.pullbackCongr hua.symm).hom.app N.obj ≫
       (Scheme.Modules.pullbackComp u a).inv.app N.obj ≫
       (Scheme.Modules.pullback u).map Ψ.hom ≫
       (Scheme.Modules.pullbackComp u q).hom.app N.obj ≫
       (Scheme.Modules.pullbackCongr huq).hom.app N.obj ≫
       (Scheme.Modules.pullbackId Z.left).hom.app N.obj =
         𝟙 N.obj) := by
  intro N a q u hua huq
  exact dual_module_unit ⟨(Scheme.Hom.conormal i.left).obj, hC⟩ hua huq
    (equivariantConormalPullbackIso (G := G) i) (equivariantConormalPullbackIso_unit (G := G) i)
    (equivariantNormalPullbackIso (G := G) i hC) (equivariantNormalPullbackIso_eq (G := G) i hC) Ψ hΨ

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism `a^* N ≅ q^* N` of the normal bundle satisfies the cocycle law, for any proofs
of the equalities of maps. -/
theorem equivariantNormalPullbackIso_cocycle {S : Scheme.{u}} {G : Over S} [GrpObj G]
    [Flat G.hom] {Z W : Over S} [ModObj G Z] [ModObj G W] (i : Z ⟶ W)
    [IsClosedImmersion i.left] [IsModHom G i]
    (hC : Scheme.Modules.isFiniteLocallyFree Z.left ((Scheme.Hom.conormal i.left).obj))
    (Ψ : (Scheme.Modules.pullback (ModObj.smul (M := G) (X := Z)).left).obj
        (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i.left).obj, hC⟩).obj ≅
      (Scheme.Modules.pullback (snd G Z).left).obj
        (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i.left).obj, hC⟩).obj)
    (hΨ : Ψ = (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ _)).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree (G ⊗ Z).left).ι.mapIso
        (equivariantNormalPullbackIso (G := G) i hC) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ _))
    (hma : (μ[G] ▷ Z).left ≫ (ModObj.smul (M := G) (X := Z)).left =
      ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left ≫ (ModObj.smul (M := G) (X := Z)).left)
    (hbq : ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left ≫ (snd G Z).left =
      ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left ≫ (ModObj.smul (M := G) (X := Z)).left)
    (hmq : (μ[G] ▷ Z).left ≫ (snd G Z).left = ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left ≫ (snd G Z).left) :
    (Scheme.Modules.pullbackComp (μ[G] ▷ Z).left
        (ModObj.smul (M := G) (X := Z)).left).inv.app (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i.left).obj, hC⟩).obj ≫
      (Scheme.Modules.pullback (μ[G] ▷ Z).left).map Ψ.hom ≫
      (Scheme.Modules.pullbackComp (μ[G] ▷ Z).left
        (snd G Z).left).hom.app (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i.left).obj, hC⟩).obj ≫
      (Scheme.Modules.pullbackCongr hmq).hom.app (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i.left).obj, hC⟩).obj =
    (Scheme.Modules.pullbackCongr hma).hom.app (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i.left).obj, hC⟩).obj ≫
      (Scheme.Modules.pullbackComp ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left
        (ModObj.smul (M := G) (X := Z)).left).inv.app (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i.left).obj, hC⟩).obj ≫
      (Scheme.Modules.pullback ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left).map Ψ.hom ≫
      (Scheme.Modules.pullbackComp ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left
        (snd G Z).left).hom.app (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i.left).obj, hC⟩).obj ≫
      (Scheme.Modules.pullbackCongr hbq).hom.app (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i.left).obj, hC⟩).obj ≫
      (Scheme.Modules.pullbackComp ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left
        (ModObj.smul (M := G) (X := Z)).left).inv.app (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i.left).obj, hC⟩).obj ≫
      (Scheme.Modules.pullback ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left).map Ψ.hom ≫
      (Scheme.Modules.pullbackComp ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left
        (snd G Z).left).hom.app (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i.left).obj, hC⟩).obj := by
  have he := equivariantConormalPullbackIso_cocycle_aux (G := G) i hmq hbq hma
  have hψ := equivariantNormalPullbackIso_eq (G := G) i hC
  have k := dual_module_cocycle_of_isFiniteLocallyFree (Scheme.Hom.conormal i.left).obj hC
    hma hbq hmq (equivariantConormalPullbackIso (G := G) i)
  with_reducible have k1 := k he
  with_reducible have k2 := k1 (equivariantNormalPullbackIso (G := G) i hC) hψ
  with_reducible exact k2 Ψ hΨ

/-- The unit law for the isomorphism `a^* N ≅ q^* N` of the normal bundle, for any names of the
schemes, the maps and the normal bundle. -/
theorem equivariantNormalPullbackIso_unit_of_heq {S : Scheme.{u}} {G : Over S} [GrpObj G]
    [Flat G.hom] {Z W : Over S} [ModObj G Z] [ModObj G W] (i : Z ⟶ W)
    [IsClosedImmersion i.left] [IsModHom G i]
    (hC : Scheme.Modules.isFiniteLocallyFree Z.left ((Scheme.Hom.conormal i.left).obj))
    (Φ : (Scheme.Modules.pullback (ModObj.smul (M := G) (X := Z)).left).obj (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i.left).obj, hC⟩).obj ≅ (Scheme.Modules.pullback (snd G Z).left).obj (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i.left).obj, hC⟩).obj)
    (hΦ : Φ = (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ _)).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree (G ⊗ Z).left).ι.mapIso
        (equivariantNormalPullbackIso (G := G) i hC) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ _))
    {X X' : Scheme.{u}} (hX : X = Z.left) (hX' : X' = (G ⊗ Z).left)
    {a q : X' ⟶ X} (ha : a ≍ (ModObj.smul (M := G) (X := Z)).left) (hq : q ≍ (snd G Z).left)
    (E : X.Modules) (hE : E ≍ (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i.left).obj, hC⟩).obj)
    (Ψ : (Scheme.Modules.pullback a).obj E ≅ (Scheme.Modules.pullback q).obj E) (hΨ : Ψ ≍ Φ)
    {u : X ⟶ X'} (hu : u ≍ ((λ_ Z).inv ≫ η[G] ▷ Z).left) (hua : u ≫ a = 𝟙 X) (huq : u ≫ q = 𝟙 X) :
    (Scheme.Modules.pullbackId X).inv.app E ≫ (Scheme.Modules.pullbackCongr hua.symm).hom.app E ≫
      (Scheme.Modules.pullbackComp u a).inv.app E ≫ (Scheme.Modules.pullback u).map Ψ.hom ≫
      (Scheme.Modules.pullbackComp u q).hom.app E ≫ (Scheme.Modules.pullbackCongr huq).hom.app E ≫
      (Scheme.Modules.pullbackId X).hom.app E = 𝟙 E := by
  subst hX hX'
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hq
  obtain rfl := eq_of_heq hu
  obtain rfl := eq_of_heq hE
  obtain rfl := eq_of_heq hΨ
  exact equivariantNormalPullbackIso_unit (G := G) i hC Ψ hΦ

/-- The cocycle law for the isomorphism `a^* N ≅ q^* N` of the normal bundle, for any names of the
schemes, the maps and the normal bundle. -/
theorem equivariantNormalPullbackIso_cocycle_of_heq {S : Scheme.{u}} {G : Over S} [GrpObj G]
    [Flat G.hom] {Z W : Over S} [ModObj G Z] [ModObj G W] (i : Z ⟶ W)
    [IsClosedImmersion i.left] [IsModHom G i]
    (hC : Scheme.Modules.isFiniteLocallyFree Z.left ((Scheme.Hom.conormal i.left).obj))
    (Φ : (Scheme.Modules.pullback (ModObj.smul (M := G) (X := Z)).left).obj (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i.left).obj, hC⟩).obj ≅ (Scheme.Modules.pullback (snd G Z).left).obj (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i.left).obj, hC⟩).obj)
    (hΦ : Φ = (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ _)).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree (G ⊗ Z).left).ι.mapIso
        (equivariantNormalPullbackIso (G := G) i hC) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ _))
    {X X' : Scheme.{u}} (hX : X = Z.left) (hX' : X' = (G ⊗ Z).left)
    {a q : X' ⟶ X} (ha : a ≍ (ModObj.smul (M := G) (X := Z)).left) (hq : q ≍ (snd G Z).left)
    (E : X.Modules) (hE : E ≍ (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i.left).obj, hC⟩).obj)
    (Ψ : (Scheme.Modules.pullback a).obj E ≅ (Scheme.Modules.pullback q).obj E) (hΨ : Ψ ≍ Φ)
    {X'' : Scheme.{u}} (hX'' : X'' = ((G ⊗ G) ⊗ Z).left) {m b r : X'' ⟶ X'}
    (hm : m ≍ (μ[G] ▷ Z).left)
    (hb : b ≍ ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left)
    (hr : r ≍ ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left)
    (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q) :
    (Scheme.Modules.pullbackComp m a).inv.app E ≫ (Scheme.Modules.pullback m).map Ψ.hom ≫
      (Scheme.Modules.pullbackComp m q).hom.app E ≫ (Scheme.Modules.pullbackCongr hmq).hom.app E =
    (Scheme.Modules.pullbackCongr hma).hom.app E ≫ (Scheme.Modules.pullbackComp b a).inv.app E ≫
      (Scheme.Modules.pullback b).map Ψ.hom ≫ (Scheme.Modules.pullbackComp b q).hom.app E ≫
      (Scheme.Modules.pullbackCongr hbq).hom.app E ≫ (Scheme.Modules.pullbackComp r a).inv.app E ≫
      (Scheme.Modules.pullback r).map Ψ.hom ≫ (Scheme.Modules.pullbackComp r q).hom.app E := by
  subst hX hX' hX''
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hq
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq hr
  obtain rfl := eq_of_heq hE
  obtain rfl := eq_of_heq hΨ
  exact equivariantNormalPullbackIso_cocycle (G := G) i hC Ψ hΦ hma hbq hmq

end HodgeAtoms
