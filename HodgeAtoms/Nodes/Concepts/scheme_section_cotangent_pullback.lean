module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.GwMarkedSectionCotangentLine
public import HodgeAtoms.Nodes.Concepts.GwMarkedSectionCotangentLine.api

public noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open PresheafOfModulesOfCommRing

namespace HodgeAtoms.Nodes.Concepts

/-- Given a commutative diagram of schemes with compatible sections, i.e.,
`π ∘ φ = g ∘ π'` and `φ ∘ σ' = σ ∘ f` (written as `φ ≫ π = π' ≫ g` and `σ' ≫ φ = f ≫ σ`
in diagrammatic order), the canonical pullback morphism of pulled-back relative differential
sheaves `f^* (σ^* Ω_{U/M}) ⟶ σ'^* Ω_{U'/M'}` induced by differentiating pulled-back local
functions along `φ`. -/
@[blueprint "scheme_section_cotangent_pullback"]
def schemeSectionCotangentPullback
    {S U M S' U' M' : Scheme.{u}}
    (π : U ⟶ M) (σ : S ⟶ U)
    (π' : U' ⟶ M') (σ' : S' ⟶ U')
    (f : S' ⟶ S) (φ : U' ⟶ U) (g : M' ⟶ M)
    (hπ : φ ≫ π = π' ≫ g) (hσ : σ' ≫ φ = f ≫ σ) :
    (Scheme.Modules.pullback f).obj (gwMarkedSectionCotangentLine.{u} π σ) ⟶
      gwMarkedSectionCotangentLine.{u} π' σ' := by
  let α : (TopCat.Sheaf.pullback CommRingCat π.base).obj M.sheaf ⟶ U.sheaf :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat π.base).homEquiv
      M.sheaf U.sheaf).symm ⟨π.c⟩
  let α' : (TopCat.Sheaf.pullback CommRingCat π'.base).obj M'.sheaf ⟶ U'.sheaf :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat π'.base).homEquiv
      M'.sheaf U'.sheaf).symm ⟨π'.c⟩
  let P := DifferentialsConstruction.relativeDifferentials' α.hom
  let P' := DifferentialsConstruction.relativeDifferentials' α'.hom
  let Ω : U.Modules :=
    (PresheafOfModules.sheafification (𝟙 U.ringCatSheaf.obj)).obj P
  let Ω' : U'.Modules :=
    (PresheafOfModules.sheafification (𝟙 U'.ringCatSheaf.obj)).obj P'
  let d' : Derivation' (R := U'.sheaf.obj) Ω'.val α'.hom :=
    (DifferentialsConstruction.derivation' α'.hom).postcomp
      ((PresheafOfModules.sheafificationAdjunction (𝟙 U'.ringCatSheaf.obj)).unit.app P')
  let pushΩ' : U.Modules := (Scheme.Modules.pushforward φ).obj Ω'
  let adjπ := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat π.base
  let adjπ' := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat π'.base
  let F := (TopCat.Sheaf.pullback CommRingCat π'.base).obj M'.sheaf
  let η' : M'.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat π'.base).obj F :=
    adjπ'.unit.app M'.sheaf
  have hpre : ∀ V : M.Opens,
      (Opens.map π'.base).obj ((Opens.map g.base).obj V) =
        (Opens.map φ.base).obj ((Opens.map π.base).obj V) := by
    intro V
    change (Opens.map (π' ≫ g).base).obj V = (Opens.map (φ ≫ π).base).obj V
    rw [hπ]
  let eComp : (TopCat.Sheaf.pushforward CommRingCat g.base).obj
      ((TopCat.Sheaf.pushforward CommRingCat π'.base).obj F) ⟶
      (TopCat.Sheaf.pushforward CommRingCat π.base).obj
        ((TopCat.Sheaf.pushforward CommRingCat φ.base).obj F) :=
    { hom :=
        { app := fun V => eqToHom (congrArg (fun W => F.obj.obj (op W)) (hpre V.unop))
          naturality := fun V W r => by
            change F.obj.map ((Opens.map π'.base).map ((Opens.map g.base).map r.unop)).op ≫
                eqToHom (congrArg (fun W => F.obj.obj (op W)) (hpre W.unop)) =
              eqToHom (congrArg (fun W => F.obj.obj (op W)) (hpre V.unop)) ≫
                F.obj.map ((Opens.map φ.base).map ((Opens.map π.base).map r.unop)).op
            have hr : (Opens.map φ.base).map ((Opens.map π.base).map r.unop) ≫
                eqToHom (hpre V.unop).symm =
                eqToHom (hpre W.unop).symm ≫
                  (Opens.map π'.base).map ((Opens.map g.base).map r.unop) := by
              apply Subsingleton.elim
            have hrop := congrArg (fun k => F.obj.map k.op) hr
            simpa [Functor.map_comp, eqToHom_map] using hrop.symm } }
  let gc : M.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat g.base).obj M'.sheaf := ⟨g.c⟩
  let φc : U.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat φ.base).obj U'.sheaf := ⟨φ.c⟩
  let β : (TopCat.Sheaf.pullback CommRingCat π.base).obj M.sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat φ.base).obj F :=
    (adjπ.homEquiv _ _).symm
      (gc ≫ (TopCat.Sheaf.pushforward CommRingCat g.base).map η' ≫ eComp)
  have hβ : β ≫ (TopCat.Sheaf.pushforward CommRingCat φ.base).map α' = α ≫ φc := by
    apply (adjπ.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply,
      Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    change (g.c.app V ≫ η'.hom.app (op ((Opens.map g.base).obj V.unop)) ≫
        eqToHom (congrArg (fun W => F.obj.obj (op W)) (hpre V.unop))) ≫
        α'.hom.app (op ((Opens.map φ.base).obj ((Opens.map π.base).obj V.unop))) =
      π.c.app V ≫ φ.c.app (op ((Opens.map π.base).obj V.unop))
    have hα' : η' ≫ (TopCat.Sheaf.pushforward CommRingCat π'.base).map α' =
        (⟨π'.c⟩ : M'.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat π'.base).obj U'.sheaf) := by
      change adjπ'.homEquiv M'.sheaf U'.sheaf α' = ⟨π'.c⟩
      exact Equiv.apply_symm_apply _ _
    have hα'V : η'.hom.app (op ((Opens.map g.base).obj V.unop)) ≫
        α'.hom.app (op ((Opens.map π'.base).obj ((Opens.map g.base).obj V.unop))) =
        π'.c.app (op ((Opens.map g.base).obj V.unop)) :=
      congrArg (fun k => k.hom.app (op ((Opens.map g.base).obj V.unop))) hα'
    have hnat : eqToHom (congrArg (fun W => F.obj.obj (op W)) (hpre V.unop)) ≫
        α'.hom.app (op ((Opens.map φ.base).obj ((Opens.map π.base).obj V.unop))) =
        α'.hom.app (op ((Opens.map π'.base).obj ((Opens.map g.base).obj V.unop))) ≫
          eqToHom (congrArg (fun W => U'.sheaf.obj.obj (op W)) (hpre V.unop)) := by
      have := α'.hom.naturality (eqToHom (hpre V.unop).symm).op
      simpa [eqToHom_map] using this
    rw [Category.assoc, Category.assoc]
    erw [hnat]
    have hstep : η'.hom.app (op ((Opens.map g.base).obj V.unop)) ≫
        (α'.hom.app (op ((Opens.map π'.base).obj ((Opens.map g.base).obj V.unop))) ≫
          eqToHom (congrArg (fun W => U'.sheaf.obj.obj (op W)) (hpre V.unop))) =
        π'.c.app (op ((Opens.map g.base).obj V.unop)) ≫
          eqToHom (congrArg (fun W => U'.sheaf.obj.obj (op W)) (hpre V.unop)) := by
      erw [← Category.assoc, hα'V]
    erw [hstep]
    have h1 : ∀ {k₁ k₂ : U' ⟶ M} (hk : k₁ = k₂),
        k₂.c.app V ≫ eqToHom (by rw [hk]) = k₁.c.app V := by
      intro k₁ k₂ hk
      subst hk
      simp
    rw [← Category.assoc]
    exact h1 hπ
  let D : Derivation' (R := U.sheaf.obj) pushΩ'.val α.hom :=
    { d := fun {V} => d'.d.comp (φ.c.app V).hom.toAddMonoidHom
      d_mul := fun {V} a b => by
        change d'.d (φ.c.app V (a * b)) = _
        rw [map_mul, d'.d_mul]
        rfl
      d_map := fun {V W} r a => by
        change d'.d (φ.c.app W (U.presheaf.map r a)) = _
        have hnat : φ.c.app W (U.presheaf.map r a) =
            U'.sheaf.obj.map ((Opens.map φ.base).map r.unop).op (φ.c.app V a) :=
          congrArg (fun k => k a) (φ.c.naturality r)
        rw [hnat, d'.d_map]
        rfl
      d_app := fun {V} a => by
        change d'.d (φ.c.app V (α.hom.app V a)) = 0
        have h : α'.hom.app (op ((Opens.map φ.base).obj V.unop)) (β.hom.app V a) =
            φ.c.app V (α.hom.app V a) :=
          congrArg (fun t => t.hom.app V a) hβ
        rw [← h]
        exact d'.d_app (β.hom.app V a) }
  let ψPre : P ⟶ pushΩ'.val := (DifferentialsConstruction.isUniversal' α.hom).desc D
  let ψSh : Ω ⟶ pushΩ' :=
    ((PresheafOfModules.sheafificationAdjunction (𝟙 U.ringCatSheaf.obj)).homEquiv P pushΩ').symm ψPre
  let dφ : (Scheme.Modules.pullback φ).obj Ω ⟶ Ω' :=
    ((Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv Ω Ω').symm ψSh
  have hΩ : gwMarkedSectionCotangentLine π σ = (Scheme.Modules.pullback σ).obj Ω :=
    gwMarkedSectionCotangentLine_eq π σ
  have hΩ' : gwMarkedSectionCotangentLine π' σ' = (Scheme.Modules.pullback σ').obj Ω' :=
    gwMarkedSectionCotangentLine_eq π' σ'
  exact (Scheme.Modules.pullback f).map (eqToHom hΩ) ≫
    (Scheme.Modules.pullbackComp f σ).hom.app Ω ≫
    (Scheme.Modules.pullbackCongr hσ.symm).hom.app Ω ≫
    (Scheme.Modules.pullbackComp σ' φ).inv.app Ω ≫
    (Scheme.Modules.pullback σ').map dφ ≫ eqToHom hΩ'.symm

/-- Expanded form of `schemeSectionCotangentPullback`: the composite through the two
presentations of the relative differentials. Proved by `rfl`, keeping the definition sealed
for clients in other modules. -/
theorem schemeSectionCotangentPullback_expand
    {S U M S' U' M' : Scheme.{u}}
    (π : U ⟶ M) (σ : S ⟶ U) (π' : U' ⟶ M') (σ' : S' ⟶ U')
    (f : S' ⟶ S) (φ : U' ⟶ U) (g : M' ⟶ M)
    (hπ : φ ≫ π = π' ≫ g) (hσ : σ' ≫ φ = f ≫ σ) :
    schemeSectionCotangentPullback π σ π' σ' f φ g hπ hσ =
  let α : (TopCat.Sheaf.pullback CommRingCat π.base).obj M.sheaf ⟶ U.sheaf :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat π.base).homEquiv
      M.sheaf U.sheaf).symm ⟨π.c⟩
  let α' : (TopCat.Sheaf.pullback CommRingCat π'.base).obj M'.sheaf ⟶ U'.sheaf :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat π'.base).homEquiv
      M'.sheaf U'.sheaf).symm ⟨π'.c⟩
  let P := DifferentialsConstruction.relativeDifferentials' α.hom
  let P' := DifferentialsConstruction.relativeDifferentials' α'.hom
  let Ω : U.Modules :=
    (PresheafOfModules.sheafification (𝟙 U.ringCatSheaf.obj)).obj P
  let Ω' : U'.Modules :=
    (PresheafOfModules.sheafification (𝟙 U'.ringCatSheaf.obj)).obj P'
  let d' : Derivation' (R := U'.sheaf.obj) Ω'.val α'.hom :=
    (DifferentialsConstruction.derivation' α'.hom).postcomp
      ((PresheafOfModules.sheafificationAdjunction (𝟙 U'.ringCatSheaf.obj)).unit.app P')
  let pushΩ' : U.Modules := (Scheme.Modules.pushforward φ).obj Ω'
  let adjπ := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat π.base
  let adjπ' := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat π'.base
  let F := (TopCat.Sheaf.pullback CommRingCat π'.base).obj M'.sheaf
  let η' : M'.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat π'.base).obj F :=
    adjπ'.unit.app M'.sheaf
  have hpre : ∀ V : M.Opens,
      (Opens.map π'.base).obj ((Opens.map g.base).obj V) =
        (Opens.map φ.base).obj ((Opens.map π.base).obj V) := by
    intro V
    change (Opens.map (π' ≫ g).base).obj V = (Opens.map (φ ≫ π).base).obj V
    rw [hπ]
  let eComp : (TopCat.Sheaf.pushforward CommRingCat g.base).obj
      ((TopCat.Sheaf.pushforward CommRingCat π'.base).obj F) ⟶
      (TopCat.Sheaf.pushforward CommRingCat π.base).obj
        ((TopCat.Sheaf.pushforward CommRingCat φ.base).obj F) :=
    { hom :=
        { app := fun V => eqToHom (congrArg (fun W => F.obj.obj (op W)) (hpre V.unop))
          naturality := fun V W r => by
            change F.obj.map ((Opens.map π'.base).map ((Opens.map g.base).map r.unop)).op ≫
                eqToHom (congrArg (fun W => F.obj.obj (op W)) (hpre W.unop)) =
              eqToHom (congrArg (fun W => F.obj.obj (op W)) (hpre V.unop)) ≫
                F.obj.map ((Opens.map φ.base).map ((Opens.map π.base).map r.unop)).op
            have hr : (Opens.map φ.base).map ((Opens.map π.base).map r.unop) ≫
                eqToHom (hpre V.unop).symm =
                eqToHom (hpre W.unop).symm ≫
                  (Opens.map π'.base).map ((Opens.map g.base).map r.unop) := by
              apply Subsingleton.elim
            have hrop := congrArg (fun k => F.obj.map k.op) hr
            simpa [Functor.map_comp, eqToHom_map] using hrop.symm } }
  let gc : M.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat g.base).obj M'.sheaf := ⟨g.c⟩
  let φc : U.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat φ.base).obj U'.sheaf := ⟨φ.c⟩
  let β : (TopCat.Sheaf.pullback CommRingCat π.base).obj M.sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat φ.base).obj F :=
    (adjπ.homEquiv _ _).symm
      (gc ≫ (TopCat.Sheaf.pushforward CommRingCat g.base).map η' ≫ eComp)
  have hβ : β ≫ (TopCat.Sheaf.pushforward CommRingCat φ.base).map α' = α ≫ φc := by
    apply (adjπ.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply,
      Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    change (g.c.app V ≫ η'.hom.app (op ((Opens.map g.base).obj V.unop)) ≫
        eqToHom (congrArg (fun W => F.obj.obj (op W)) (hpre V.unop))) ≫
        α'.hom.app (op ((Opens.map φ.base).obj ((Opens.map π.base).obj V.unop))) =
      π.c.app V ≫ φ.c.app (op ((Opens.map π.base).obj V.unop))
    have hα' : η' ≫ (TopCat.Sheaf.pushforward CommRingCat π'.base).map α' =
        (⟨π'.c⟩ : M'.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat π'.base).obj U'.sheaf) := by
      change adjπ'.homEquiv M'.sheaf U'.sheaf α' = ⟨π'.c⟩
      exact Equiv.apply_symm_apply _ _
    have hα'V : η'.hom.app (op ((Opens.map g.base).obj V.unop)) ≫
        α'.hom.app (op ((Opens.map π'.base).obj ((Opens.map g.base).obj V.unop))) =
        π'.c.app (op ((Opens.map g.base).obj V.unop)) :=
      congrArg (fun k => k.hom.app (op ((Opens.map g.base).obj V.unop))) hα'
    have hnat : eqToHom (congrArg (fun W => F.obj.obj (op W)) (hpre V.unop)) ≫
        α'.hom.app (op ((Opens.map φ.base).obj ((Opens.map π.base).obj V.unop))) =
        α'.hom.app (op ((Opens.map π'.base).obj ((Opens.map g.base).obj V.unop))) ≫
          eqToHom (congrArg (fun W => U'.sheaf.obj.obj (op W)) (hpre V.unop)) := by
      have := α'.hom.naturality (eqToHom (hpre V.unop).symm).op
      simpa [eqToHom_map] using this
    rw [Category.assoc, Category.assoc]
    erw [hnat]
    have hstep : η'.hom.app (op ((Opens.map g.base).obj V.unop)) ≫
        (α'.hom.app (op ((Opens.map π'.base).obj ((Opens.map g.base).obj V.unop))) ≫
          eqToHom (congrArg (fun W => U'.sheaf.obj.obj (op W)) (hpre V.unop))) =
        π'.c.app (op ((Opens.map g.base).obj V.unop)) ≫
          eqToHom (congrArg (fun W => U'.sheaf.obj.obj (op W)) (hpre V.unop)) := by
      erw [← Category.assoc, hα'V]
    erw [hstep]
    have h1 : ∀ {k₁ k₂ : U' ⟶ M} (hk : k₁ = k₂),
        k₂.c.app V ≫ eqToHom (by rw [hk]) = k₁.c.app V := by
      intro k₁ k₂ hk
      subst hk
      simp
    rw [← Category.assoc]
    exact h1 hπ
  let D : Derivation' (R := U.sheaf.obj) pushΩ'.val α.hom :=
    { d := fun {V} => d'.d.comp (φ.c.app V).hom.toAddMonoidHom
      d_mul := fun {V} a b => by
        change d'.d (φ.c.app V (a * b)) = _
        rw [map_mul, d'.d_mul]
        rfl
      d_map := fun {V W} r a => by
        change d'.d (φ.c.app W (U.presheaf.map r a)) = _
        have hnat : φ.c.app W (U.presheaf.map r a) =
            U'.sheaf.obj.map ((Opens.map φ.base).map r.unop).op (φ.c.app V a) :=
          congrArg (fun k => k a) (φ.c.naturality r)
        rw [hnat, d'.d_map]
        rfl
      d_app := fun {V} a => by
        change d'.d (φ.c.app V (α.hom.app V a)) = 0
        have h : α'.hom.app (op ((Opens.map φ.base).obj V.unop)) (β.hom.app V a) =
            φ.c.app V (α.hom.app V a) :=
          congrArg (fun t => t.hom.app V a) hβ
        rw [← h]
        exact d'.d_app (β.hom.app V a) }
  let ψPre : P ⟶ pushΩ'.val := (DifferentialsConstruction.isUniversal' α.hom).desc D
  let ψSh : Ω ⟶ pushΩ' :=
    ((PresheafOfModules.sheafificationAdjunction (𝟙 U.ringCatSheaf.obj)).homEquiv P pushΩ').symm ψPre
  let dφ : (Scheme.Modules.pullback φ).obj Ω ⟶ Ω' :=
    ((Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv Ω Ω').symm ψSh
  (Scheme.Modules.pullback f).map (eqToHom (gwMarkedSectionCotangentLine_eq π σ)) ≫
    (Scheme.Modules.pullbackComp f σ).hom.app Ω ≫
    (Scheme.Modules.pullbackCongr hσ.symm).hom.app Ω ≫
    (Scheme.Modules.pullbackComp σ' φ).inv.app Ω ≫
    (Scheme.Modules.pullback σ').map dφ ≫ eqToHom (gwMarkedSectionCotangentLine_eq π' σ').symm := by
  rfl


end HodgeAtoms.Nodes.Concepts
