module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.dm_stack_nowhere_vanishing_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.dm_stack_nowhere_vanishing_section
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.CategoryTheory.Sites.Point.OfIsCofiltered
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentGrothendieck

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- The value of a section of a zero module at every chart point is zero. -/
theorem IsNowhereVanishing.not_isZero {B : Scheme.{u}}
    {Y : {Y : StackOver B // IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y}}
    {F : {F : SheafOfModules.{u + 1} (structureSheaf Y.val.X.toSchPseudofunctor) //
      F.IsLocallyFree}}
    {ξ : F.val.sections} (hξ : IsNowhereVanishing Y F ξ)
    (U : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack U) Y.val.X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a) (p : U) :
    ¬ IsZero F.val := by
  intro hF
  have hzero : ∀ i, ξ.val i = 0 := fun i =>
    Stacks.Root.SheafOfModules.eq_zero_of_isZero hF _ (ξ.val i)
  apply hξ U a ha p
  have hmap : ∀ {M N : AddCommGrpCat.{u + 1}} (f : M ⟶ N), f 0 = 0 :=
    fun f => map_zero f.hom
  rw [hzero]
  erw [hmap, TensorProduct.zero_tmul]

/-- Helper for `IsNowhereVanishing.of_local_retraction`, abstracting away `zariskiRestriction`. -/
private theorem fiber_tmul_ne_zero_of_local_retraction {U : Scheme.{u}}
    (M : SheafOfModules.{u + 1} U.ringCatSheaf) (σ : M.val.obj (op ⊤)) (p : U)
    (hp : ∀ ⦃V : U.Opens⦄ (S : Sieve V)
      (hS : S ∈ Opens.grothendieckTopology U V) ⦃W' : OpenNhds p⦄
      (f : (OpenNhds.inclusion p).obj W' ⟶ V),
      ∃ (Z : U.Opens) (g : Z ⟶ V) (hg : S g)
        (T : OpenNhds p) (q : T ⟶ W') (a : (OpenNhds.inclusion p).obj T ⟶ Z),
          a ≫ g = (OpenNhds.inclusion p).map q ≫ f)
    (W : OpenNhds p)
    (ρ : ∀ (V : U.Opens), V ≤ W.val →
      M.val.obj (op V) →ₗ[U.ringCatSheaf.obj.obj (op V)] U.ringCatSheaf.obj.obj (op V))
    (hnat : ∀ {V₁ V₂ : U.Opens} (h₁ : V₁ ≤ W.val) (h₂ : V₂ ≤ W.val) (i : V₁ ⟶ V₂)
      (m : M.val.obj (op V₂)),
      ρ V₁ h₁ (M.val.map i.op m) = U.ringCatSheaf.obj.map i.op (ρ V₂ h₂ m))
    (hunit : ρ W.val le_rfl (M.val.map (homOfLE le_top : W.val ⟶ ⊤).op σ) = 1) :
    letI : InitiallySmall.{u} (OpenNhds p) := initiallySmall_of_essentiallySmall _
    let R := (OpenNhds.inclusion p).op ⋙ U.presheaf
    let A := (OpenNhds.inclusion p).op ⋙ M.val.presheaf
    letI (i : (OpenNhds p)ᵒᵖ) : Module ((R ⋙ forget₂ CommRingCat RingCat).obj i)
        (A.obj i) := (M.val.obj ((OpenNhds.inclusion p).op.obj i)).isModule
    letI : Module (U.presheaf.stalk p)
        (((GrothendieckTopology.Point.ofIsCofiltered.{u} (OpenNhds.inclusion p) hp).presheafFiber
          (A := Ab.{u + 1})).obj M.val.presheaf) :=
      Limits.IsColimit.module.{u, u, u + 1} (R ⋙ forget₂ CommRingCat RingCat) A
        (fun f r m => by
          set_option backward.isDefEq.respectTransparency false in
            exact M.val.map_smul ((OpenNhds.inclusion p).op.map f) r m)
        (Limits.isColimitOfPreserves (forget₂ CommRingCat RingCat) (Limits.colimit.isColimit R))
        (GrothendieckTopology.Point.isColimitPresheafFiberOfIsCofilteredCocone.{u}
          (A := Ab.{u + 1}) (OpenNhds.inclusion p) hp M.val.presheaf)
    letI : Module (U.presheaf.stalk p) (U.residueField p) :=
      (U.residue p).hom.toModule
    TensorProduct.tmul (U.presheaf.stalk p)
      (GrothendieckTopology.Point.toPresheafFiberOfIsCofiltered.{u} (A := Ab.{u + 1})
        (OpenNhds.inclusion p) hp ⟨⊤, True.intro⟩ M.val.presheaf σ)
      (1 : U.residueField p) ≠ 0 := by
  intro R A hzero
  letI : InitiallySmall.{u} (OpenNhds p) := initiallySmall_of_essentiallySmall _
  letI (i : (OpenNhds p)ᵒᵖ) : Module ((R ⋙ forget₂ CommRingCat RingCat).obj i)
      (A.obj i) := (M.val.obj ((OpenNhds.inclusion p).op.obj i)).isModule
  let cM : Cocone A := GrothendieckTopology.Point.presheafFiberOfIsCofilteredCocone.{u}
    (A := Ab.{u + 1}) (OpenNhds.inclusion p) hp M.val.presheaf
  let hc : IsColimit cM :=
    GrothendieckTopology.Point.isColimitPresheafFiberOfIsCofilteredCocone.{u}
      (A := Ab.{u + 1}) (OpenNhds.inclusion p) hp M.val.presheaf
  let cR := Limits.isColimitOfPreserves (forget₂ CommRingCat RingCat) (Limits.colimit.isColimit R)
  have hsmul_pres : ∀ {i j : (OpenNhds p)ᵒᵖ} (f : i ⟶ j)
      (r : (R ⋙ forget₂ CommRingCat RingCat).obj i) (m : A.obj i),
      A.map f (r • m) = (R ⋙ forget₂ CommRingCat RingCat).map f r • A.map f m := by
    intro i j f r m
    set_option backward.isDefEq.respectTransparency false in
      exact M.val.map_smul ((OpenNhds.inclusion p).op.map f) r m
  let hmod : Module (U.presheaf.stalk p)
      (((GrothendieckTopology.Point.ofIsCofiltered.{u} (OpenNhds.inclusion p) hp).presheafFiber
        (A := Ab.{u + 1})).obj M.val.presheaf) :=
    Limits.IsColimit.module.{u, u, u + 1} (R ⋙ forget₂ CommRingCat RingCat) A
      hsmul_pres cR hc
  letI : Module (U.presheaf.stalk p)
      (((GrothendieckTopology.Point.ofIsCofiltered.{u} (OpenNhds.inclusion p) hp).presheafFiber
        (A := Ab.{u + 1})).obj M.val.presheaf) := hmod
  letI : Module (U.presheaf.stalk p) cM.pt := hmod
  letI : Module (U.presheaf.stalk p) (U.residueField p) :=
    (U.residue p).hom.toModule
  let c : Cocone A :=
    { pt := AddCommGrpCat.of (ULift.{u + 1} (U.presheaf.stalk p))
      ι :=
        { app := fun i =>
            let hleL : i.unop.val ⊓ W.val ⟶ i.unop.val := homOfLE inf_le_left
            let g := U.presheaf.germ (i.unop.val ⊓ W.val) p ⟨i.unop.property, W.property⟩
            AddCommGrpCat.ofHom
              { toFun := fun m =>
                  ULift.up (g (ρ (i.unop.val ⊓ W.val) inf_le_right (M.val.map hleL.op m)))
                map_zero' := by
                  apply ULift.ext
                  show g.hom (ρ (i.unop.val ⊓ W.val) inf_le_right (M.val.map hleL.op 0)) = 0
                  erw [map_zero, map_zero, map_zero]
                map_add' := fun m₁ m₂ => by
                  apply ULift.ext
                  show g.hom (ρ (i.unop.val ⊓ W.val) inf_le_right (M.val.map hleL.op (m₁ + m₂))) =
                    g.hom (ρ (i.unop.val ⊓ W.val) inf_le_right (M.val.map hleL.op m₁)) +
                      g.hom (ρ (i.unop.val ⊓ W.val) inf_le_right (M.val.map hleL.op m₂))
                  erw [map_add, map_add, map_add] }
          naturality := fun {i j} f => by
            ext m
            apply ULift.ext
            dsimp [A]
            have hle1 : j.unop.val ⊓ W.val ≤ i.unop.val ⊓ W.val :=
              inf_le_inf_right W.val f.unop.le
            have hmapM :
                M.val.map (homOfLE inf_le_left : j.unop.val ⊓ W.val ⟶ j.unop.val).op
                  (M.val.map ((OpenNhds.inclusion p).op.map f) m) =
                M.val.map (homOfLE hle1).op
                  (M.val.map (homOfLE inf_le_left : i.unop.val ⊓ W.val ⟶ i.unop.val).op m) := by
              have h1 := M.val.map_comp_apply ((OpenNhds.inclusion p).op.map f)
                (homOfLE inf_le_left : j.unop.val ⊓ W.val ⟶ j.unop.val).op m
              have h2 := M.val.map_comp_apply
                (homOfLE inf_le_left : i.unop.val ⊓ W.val ⟶ i.unop.val).op (homOfLE hle1).op m
              exact h1.symm.trans (by
                have heq : (OpenNhds.inclusion p).op.map f ≫
                      (homOfLE inf_le_left : j.unop.val ⊓ W.val ⟶ j.unop.val).op =
                    (homOfLE inf_le_left : i.unop.val ⊓ W.val ⟶ i.unop.val).op ≫
                      (homOfLE hle1).op := Subsingleton.elim _ _
                rw [heq]; exact h2)
            change U.presheaf.germ (j.unop.val ⊓ W.val) p ⟨j.unop.property, W.property⟩
                (ρ (j.unop.val ⊓ W.val) inf_le_right
                  (M.val.map (homOfLE inf_le_left : j.unop.val ⊓ W.val ⟶ j.unop.val).op
                    (M.val.map ((OpenNhds.inclusion p).op.map f) m))) =
              U.presheaf.germ (i.unop.val ⊓ W.val) p ⟨i.unop.property, W.property⟩
                (ρ (i.unop.val ⊓ W.val) inf_le_right
                  (M.val.map (homOfLE inf_le_left : i.unop.val ⊓ W.val ⟶ i.unop.val).op m))
            rw [hmapM]
            have hnat' := hnat (V₁ := j.unop.val ⊓ W.val) (V₂ := i.unop.val ⊓ W.val)
              inf_le_right inf_le_right (homOfLE hle1)
              (M.val.map (homOfLE inf_le_left : i.unop.val ⊓ W.val ⟶ i.unop.val).op m)
            rw [hnat']
            exact U.presheaf.germ_res_apply (homOfLE hle1) p ⟨j.unop.property, W.property⟩ _ } }
  let ψAdd : ((GrothendieckTopology.Point.ofIsCofiltered.{u} (OpenNhds.inclusion p) hp).presheafFiber
      (A := Ab.{u + 1})).obj M.val.presheaf ⟶ c.pt := hc.desc c
  let ψ : (((GrothendieckTopology.Point.ofIsCofiltered.{u} (OpenNhds.inclusion p) hp).presheafFiber
      (A := Ab.{u + 1})).obj M.val.presheaf) →ₗ[U.presheaf.stalk p] U.presheaf.stalk p :=
    { toFun := fun x => (ψAdd.hom x).down
      map_add' := fun x y => by
        change (ψAdd.hom (x + y)).down = (ψAdd.hom x).down + (ψAdd.hom y).down
        rw [map_add]
        rfl
      map_smul' := fun r x => by
        obtain ⟨i, hi, ri, rfl⟩ := U.presheaf.exists_germ_eq r
        let r₀ : U.presheaf.stalk p := U.presheaf.germ i p hi ri
        let F := ((GrothendieckTopology.Point.ofIsCofiltered.{u}
          (OpenNhds.inclusion p) hp).presheafFiber (A := Ab.{u + 1})).obj M.val.presheaf
        let sm : F → F := fun y => @SMul.smul _ _ hmod.toSMul r₀ y
        have hsmul_colim : ∀ (j : (OpenNhds p)ᵒᵖ) (m : A.obj j),
            (ψAdd.hom (sm (cM.ι.app j m))).down = r₀ * (ψAdd.hom (cM.ι.app j m)).down := by
          intro j m
          let k : (OpenNhds p)ᵒᵖ := op ⟨i ⊓ j.unop.val, ⟨hi, j.unop.property⟩⟩
          let fj : j ⟶ k := (homOfLE (inf_le_right : i ⊓ j.unop.val ≤ j.unop.val)).op
          let rk : (R ⋙ forget₂ CommRingCat RingCat).obj k :=
            U.presheaf.map (homOfLE inf_le_left).op ri
          have hri_k : r₀ =
              U.presheaf.germ (i ⊓ j.unop.val) p ⟨hi, j.unop.property⟩ rk :=
            (U.presheaf.germ_res_apply (homOfLE inf_le_left) p ⟨hi, j.unop.property⟩ ri).symm
          have hmj_k : cM.ι.app j m = cM.ι.app k (A.map fj m) :=
            congrArg (fun g => g.hom m) (cM.w fj).symm
          have hsm : sm (cM.ι.app j m) = cM.ι.app k (rk • A.map fj m) := by
            dsimp only [sm]
            rw [hri_k, hmj_k]
            exact (Limits.IsColimit.ι_smul.{u, u, u + 1} (R ⋙ forget₂ CommRingCat RingCat) A
              hsmul_pres cR hc k rk (A.map fj m)).symm
          have hfac := congrArg (fun f => (f.hom (rk • A.map fj m)).down) (hc.fac c k)
          have hfac0 := congrArg (fun f => (f.hom (A.map fj m)).down) (hc.fac c k)
          rw [hsm, hmj_k]
          rw [show ψAdd.hom (cM.ι.app k (rk • A.map fj m)) =
              (cM.ι.app k ≫ hc.desc c).hom (rk • A.map fj m) from rfl, hfac,
            show ψAdd.hom (cM.ι.app k (A.map fj m)) =
              (cM.ι.app k ≫ hc.desc c).hom (A.map fj m) from rfl, hfac0, hri_k]
          change U.presheaf.germ (k.unop.val ⊓ W.val) p _
              (ρ (k.unop.val ⊓ W.val) inf_le_right
                (M.val.map (homOfLE inf_le_left).op (rk • A.map fj m))) =
            U.presheaf.germ (i ⊓ j.unop.val) p _ rk *
              U.presheaf.germ (k.unop.val ⊓ W.val) p _
                (ρ (k.unop.val ⊓ W.val) inf_le_right
                  (M.val.map (homOfLE inf_le_left).op (A.map fj m)))
          erw [M.val.map_smul, (ρ (k.unop.val ⊓ W.val) inf_le_right).map_smul]
          let ιk : k.unop.val ⊓ W.val ⟶ k.unop.val := homOfLE inf_le_left
          let rW : U.ringCatSheaf.obj.obj (op (k.unop.val ⊓ W.val)) :=
            U.ringCatSheaf.obj.map ιk.op rk
          change (U.presheaf.germ (k.unop.val ⊓ W.val) p _).hom
              (rW * ρ (k.unop.val ⊓ W.val) inf_le_right (M.val.map ιk.op (A.map fj m))) = _
          erw [(U.presheaf.germ (k.unop.val ⊓ W.val) p ⟨⟨hi, j.unop.property⟩, W.property⟩).hom.map_mul]
          congr 1
          exact U.presheaf.germ_res_apply ιk p ⟨⟨hi, j.unop.property⟩, W.property⟩ rk
        let f₁ : cM.pt ⟶ c.pt :=
          AddCommGrpCat.ofHom
            { toFun := fun y => ψAdd.hom (sm y)
              map_zero' := by
                have hz : sm 0 = 0 := hmod.smul_zero r₀
                exact (congrArg ψAdd.hom hz).trans ψAdd.hom.map_zero
              map_add' := fun a b => by
                have ha : sm (a + b) = sm a + sm b := hmod.smul_add r₀ a b
                exact (congrArg ψAdd.hom ha).trans (ψAdd.hom.map_add (sm a) (sm b)) }
        let f₂ : cM.pt ⟶ c.pt :=
          AddCommGrpCat.ofHom
            { toFun := fun y => ULift.up (r₀ * (ψAdd.hom y).down)
              map_zero' := by
                apply ULift.ext
                change r₀ * (ψAdd.hom 0).down = 0
                rw [ψAdd.hom.map_zero]; exact mul_zero _
              map_add' := fun a b => by
                apply ULift.ext
                change r₀ * (ψAdd.hom (a + b)).down =
                  r₀ * (ψAdd.hom a).down + r₀ * (ψAdd.hom b).down
                have hadd : (ψAdd.hom (a + b)).down = (ψAdd.hom a).down + (ψAdd.hom b).down :=
                  congrArg ULift.down (ψAdd.hom.map_add a b)
                rw [hadd]; exact mul_add _ _ _ }
        have hf : f₁ = f₂ := hc.hom_ext fun j => by
          ext m
          exact hsmul_colim j m
        exact congrArg (fun g => (g.hom x).down) hf }
  let ev : (U.presheaf.stalk p ⊗[U.presheaf.stalk p] U.residueField p) →ₗ[U.presheaf.stalk p]
      U.residueField p :=
    TensorProduct.lift (LinearMap.lsmul (U.presheaf.stalk p) (U.residueField p))
  have h1 := congrArg (fun t => ev (TensorProduct.map ψ LinearMap.id t)) hzero
  simp only [map_zero] at h1
  have hval : ev (TensorProduct.map ψ LinearMap.id
      (TensorProduct.tmul (U.presheaf.stalk p)
        (GrothendieckTopology.Point.toPresheafFiberOfIsCofiltered.{u} (A := Ab.{u + 1})
          (OpenNhds.inclusion p) hp ⟨⊤, True.intro⟩ M.val.presheaf σ)
        (1 : U.residueField p))) = 1 := by
    change (ψ (GrothendieckTopology.Point.toPresheafFiberOfIsCofiltered.{u} (A := Ab.{u + 1})
        (OpenNhds.inclusion p) hp ⟨⊤, True.intro⟩ M.val.presheaf σ)) •
      (1 : U.residueField p) = 1
    have hψ : ψ (GrothendieckTopology.Point.toPresheafFiberOfIsCofiltered.{u} (A := Ab.{u + 1})
        (OpenNhds.inclusion p) hp ⟨⊤, True.intro⟩ M.val.presheaf σ) = 1 := by
      have hfac := congrArg (fun f => (f.hom σ).down)
        (hc.fac c (op ⟨⊤, True.intro⟩))
      change ((cM.ι.app (op ⟨⊤, True.intro⟩) ≫ hc.desc c).hom σ).down = 1
      rw [hfac]
      change U.presheaf.germ ((⊤ : U.Opens) ⊓ W.val) p ⟨True.intro, W.property⟩
          (ρ ((⊤ : U.Opens) ⊓ W.val) inf_le_right
            (M.val.map (homOfLE inf_le_left : (⊤ : U.Opens) ⊓ W.val ⟶ ⊤).op σ)) = 1
      let ιW : W.val ⟶ (⊤ : U.Opens) ⊓ W.val := homOfLE (le_inf le_top le_rfl)
      rw [← U.presheaf.germ_res_apply ιW p W.property]
      have hnatW := hnat (V₁ := W.val) (V₂ := (⊤ : U.Opens) ⊓ W.val)
        le_rfl inf_le_right ιW
        (M.val.map (homOfLE inf_le_left : (⊤ : U.Opens) ⊓ W.val ⟶ ⊤).op σ)
      change U.presheaf.germ W.val p W.property
          (U.ringCatSheaf.obj.map ιW.op
            (ρ ((⊤ : U.Opens) ⊓ W.val) inf_le_right
              (M.val.map (homOfLE inf_le_left : (⊤ : U.Opens) ⊓ W.val ⟶ ⊤).op σ))) = 1
      rw [← hnatW]
      rw [show M.val.map ιW.op (M.val.map (homOfLE inf_le_left : (⊤ : U.Opens) ⊓ W.val ⟶ ⊤).op σ) =
          M.val.map (homOfLE le_top : W.val ⟶ ⊤).op σ from by
        have h1 := M.val.map_comp_apply (homOfLE inf_le_left : (⊤ : U.Opens) ⊓ W.val ⟶ ⊤).op
          ιW.op σ
        exact h1.symm.trans (by
          have heq : (homOfLE inf_le_left : (⊤ : U.Opens) ⊓ W.val ⟶ ⊤).op ≫ ιW.op =
              (homOfLE le_top : W.val ⟶ ⊤).op := Subsingleton.elim _ _
          rw [heq])]
      rw [hunit, map_one]
    rw [hψ, one_smul]
  exact one_ne_zero (hval.symm.trans h1)

/-- A section `ξ` of a locally free `𝒪_Y`-module `F` is nowhere vanishing if, for every scheme
`U`, every representable étale chart `u : h_U ⟶ Y` and every point `p ∈ U`, there is an open
neighborhood `W` of `p` in `U` and a compatible family of `𝒪_U(V)`-linear retractions
`ρ_V : F_U(V) → 𝒪_U(V)` for opens `V ≤ W` such that `ρ_W(ξ|_W) = 1`. -/
theorem IsNowhereVanishing.of_local_retraction {B : Scheme.{u}}
    {Y : {Y : StackOver B // IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y}}
    {F : {F : SheafOfModules.{u + 1} (structureSheaf Y.val.X.toSchPseudofunctor) //
      F.IsLocallyFree}}
    {ξ : F.val.sections}
    (h : ∀ (U : Scheme.{u})
      (u : (schemeStack U).toSchPseudofunctor.StrongTrans Y.val.X.toSchPseudofunctor)
      (hu : IsRepresentableWith (HoldsViaSome @Etale) u) (p : U),
      let M : SheafOfModules.{u + 1} U.ringCatSheaf :=
        (zariskiRestriction Y.val.X.toSchPseudofunctor U u hu).obj F.val
      ∃ (W : OpenNhds p)
        (ρ : ∀ (V : U.Opens), V ≤ W.val →
          M.val.obj (op V) →ₗ[U.ringCatSheaf.obj.obj (op V)] U.ringCatSheaf.obj.obj (op V)),
        (∀ {V₁ V₂ : U.Opens} (h₁ : V₁ ≤ W.val) (h₂ : V₂ ≤ W.val) (i : V₁ ⟶ V₂)
          (m : M.val.obj (op V₂)),
          ρ V₁ h₁ (M.val.map i.op m) = U.ringCatSheaf.obj.map i.op (ρ V₂ h₂ m)) ∧
        ρ W.val le_rfl (M.val.map (homOfLE le_top : W.val ⟶ ⊤).op (ξ.val _)) = 1) :
    IsNowhereVanishing Y F ξ := by
  intro U u hu p
  obtain ⟨W, ρ, hnat, hunit⟩ := h U u hu p
  exact fiber_tmul_ne_zero_of_local_retraction
    ((zariskiRestriction Y.val.X.toSchPseudofunctor U u hu).obj F.val) (ξ.val _) p
    (by
      intro V S hS W' f
      obtain ⟨Z, g, hg, hpZ⟩ := hS p (f.le W'.property)
      exact ⟨Z, g, hg, ⟨W'.val ⊓ Z, ⟨W'.property, hpZ⟩⟩,
        homOfLE (by change W'.val ⊓ Z ≤ W'.val; exact inf_le_left),
        homOfLE (by change W'.val ⊓ Z ≤ Z; exact inf_le_right), Subsingleton.elim _ _⟩)
    W ρ hnat hunit

open Opposite TopologicalSpace GrothendieckTopology.Point

/-- In any local expansion of a nowhere-vanishing section, at least one coefficient
is a unit at the given point. -/
theorem IsNowhereVanishing.exists_unit_germ {B : Scheme.{u}}
    {Y : {Y : StackOver B // IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y}}
    {F : {F : SheafOfModules.{u + 1} (structureSheaf Y.val.X.toSchPseudofunctor) //
      F.IsLocallyFree}}
    {ξ : F.val.sections} (hξ : IsNowhereVanishing Y F ξ)
    (U : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack U) Y.val.X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (p : U) (V : U.Opens) (hpV : p ∈ V) {n : ℕ}
    (c : Fin n → Γ(U, V)) :
    let M := (zariskiRestriction Y.val.X.toSchPseudofunctor U a ha).obj F.val
    ∀ (t : Fin n → M.val.obj (op V)),
      M.val.map (homOfLE (le_top : V ≤ ⊤)).op (ξ.val ((zariskiRestrictionSiteFunctor Y.val.X.toSchPseudofunctor U a ha).op.obj (op ⊤))) =
        ∑ i, (show U.ringCatSheaf.obj.obj (op V) from c i) • t i →
      ∃ i, IsUnit (U.presheaf.germ V p hpV (c i)) := by
  intro M t ht
  by_contra hn
  apply hξ U a ha p
  let : InitiallySmall.{u} (OpenNhds p) := initiallySmall_of_essentiallySmall _
  have hp : ∀ ⦃D : U.Opens⦄ (S : Sieve D)
      (hS : S ∈ Opens.grothendieckTopology U D) ⦃W : OpenNhds p⦄
      (f : (OpenNhds.inclusion p).obj W ⟶ D),
      ∃ (Z : U.Opens) (g : Z ⟶ D) (hg : S g)
        (T : OpenNhds p) (q : T ⟶ W) (b : (OpenNhds.inclusion p).obj T ⟶ Z),
          b ≫ g = (OpenNhds.inclusion p).map q ≫ f := by
    intro D S hS W f
    obtain ⟨Z, g, hg, hZ⟩ := hS p (f.le W.property)
    exact ⟨Z, g, hg, ⟨W.val ⊓ Z, W.property, hZ⟩,
      homOfLE (show W.val ⊓ Z ≤ W.val from inf_le_left),
      homOfLE (show W.val ⊓ Z ≤ Z from inf_le_right), Subsingleton.elim _ _⟩
  let R := (OpenNhds.inclusion p).op ⋙ U.presheaf
  let A := (OpenNhds.inclusion p).op ⋙ M.val.presheaf
  let (i : (OpenNhds p)ᵒᵖ) : Module ((R ⋙ forget₂ CommRingCat RingCat).obj i)
      (A.obj i) := (M.val.obj ((OpenNhds.inclusion p).op.obj i)).isModule
  have H : ∀ {i j : (OpenNhds p)ᵒᵖ} (f : i ⟶ j)
      (r : (R ⋙ forget₂ CommRingCat RingCat).obj i) (m : A.obj i),
      A.map f (r • m) = (R ⋙ forget₂ CommRingCat RingCat).map f r • A.map f m := by
    intro i j f r m
    set_option backward.isDefEq.respectTransparency false in
      exact M.val.map_smul ((OpenNhds.inclusion p).op.map f) r m
  let L := isColimitOfPreserves (forget₂ CommRingCat RingCat) (colimit.isColimit R)
  let D := isColimitPresheafFiberOfIsCofilteredCocone.{u}
    (A := Ab.{u + 1}) (OpenNhds.inclusion p) hp M.val.presheaf
  let P := (GrothendieckTopology.Point.ofIsCofiltered.{u} (OpenNhds.inclusion p) hp).presheafFiber
    (A := Ab.{u + 1}) |>.obj M.val.presheaf
  let : Module (U.presheaf.stalk p) P :=
    IsColimit.module.{u, u, u + 1} (R ⋙ forget₂ CommRingCat RingCat) A H L D
  let : Module (U.presheaf.stalk p) (U.residueField p) := (U.residue p).hom.toModule
  let germ (W : OpenNhds p) : M.val.presheaf.obj (op W.val) ⟶ P :=
    toPresheafFiberOfIsCofiltered.{u} (OpenNhds.inclusion p) hp W M.val.presheaf
  let W : OpenNhds p := ⟨V, hpV⟩
  let T : OpenNhds p := ⟨⊤, trivial⟩
  let g : M.val.obj (op V) →+ P := (germ W).hom
  let σ : M.val.obj (op ⊤) :=
    ξ.val ((zariskiRestrictionSiteFunctor Y.val.X.toSchPseudofunctor U a ha).op.obj (op ⊤))
  have he : (germ T).hom σ =
      g (∑ i, (show U.ringCatSheaf.obj.obj (op V) from c i) • t i) := by
    refine Eq.trans ?_ (congrArg g ht)
    exact (ConcreteCategory.congr_hom (toPresheafFiberOfIsCofiltered_w
      (OpenNhds.inclusion p) hp (show W ⟶ T from homOfLE (show V ≤ ⊤ from le_top))
      M.val.presheaf) σ).symm
  change TensorProduct.tmul (U.presheaf.stalk p) ((germ T).hom σ)
    (1 : U.residueField p) = 0
  rw [he, map_sum g, TensorProduct.sum_tmul]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hs : g ((show U.ringCatSheaf.obj.obj (op V) from c i) • t i) =
      U.presheaf.germ V p hpV (c i) • g (t i) :=
    IsColimit.ι_smul.{u, u, u + 1} (R ⋙ forget₂ CommRingCat RingCat) A H L D (op W) (c i) (t i)
  have hz : U.presheaf.germ V p hpV (c i) • (1 : U.residueField p) = 0 := by
    change U.residue p (U.presheaf.germ V p hpV (c i)) * 1 = 0
    rw [mul_one]
    exact Classical.byContradiction fun h => hn ⟨i, (IsLocalRing.residue_ne_zero_iff_isUnit _).mp h⟩
  rw [hs, TensorProduct.smul_tmul, hz, TensorProduct.tmul_zero]

end HodgeAtoms.Stack
