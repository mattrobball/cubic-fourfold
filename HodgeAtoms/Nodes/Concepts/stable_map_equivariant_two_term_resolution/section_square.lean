module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor.hom_of_section.api
import HodgeAtoms.Nodes.Concepts.torsor_total_space_cartesian_square
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.groupoid
import HodgeAtoms.Nodes.Concepts.bf_cone_points_surjective_over_base.total_category_lifts

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{u}} (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1})

/-- If sections of a family of torsors are naturally represented by arrows to a, the slice at a is the categorical two-pullback of the family and the trivial torsor functor. The comparison is vertical over schemes. -/
theorem frameSectionSquare
    (G : Grp (Over S)) [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (L : F.CoGrothendieck ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (h : ∀ x, (L.obj x).base = x.base)
    (hm : ∀ {x y : F.CoGrothendieck} (f : x ⟶ y),
      (L.map f).base ≫ eqToHom (h y) = eqToHom (h x) ≫ f.base)
    (a : F.CoGrothendieck)
    (s : ∀ x : F.CoGrothendieck, (x ⟶ a) → (x.base ⟶ ((torsorTotalSpace G).obj (L.obj x)).X))
    (sp : ∀ x v, s x v ≫ (L.obj x).fiber.π = eqToHom (h x).symm)
    (su : ∀ x l, l ≫ (L.obj x).fiber.π = eqToHom (h x).symm → ∃! v, s x v = l)
    (sn : ∀ {x y : F.CoGrothendieck} (f : x ⟶ y) v,
      s x (f ≫ v) ≫ ((torsorTotalSpace G).map (L.map f)).hom = f.base ≫ s y v) :
    let K := Over.forget a
    let p := K ⋙ Pseudofunctor.CoGrothendieck.forget F
    let t := trivialTorsorFunctor G
    ∃ ε : K ⋙ L ≅ p ⋙ t,
      (∀ x, ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map (ε.hom.app x) = eqToHom h) ∧
      (∀ {x y : Over a} (n : K.obj x ⟶ K.obj y) (g : p.obj x ⟶ p.obj y),
        L.map n ≫ ε.hom.app y = ε.hom.app x ≫ t.map g →
          ∃! m : x ⟶ y, K.map m = n ∧ p.map m = g) ∧
      ∀ (y : F.CoGrothendieck) (b : Over S) (ζ : L.obj y ≅ t.obj b),
        ∃ (z : Over a) (k : y ≅ K.obj z) (l : b ≅ p.obj z),
          L.map k.hom ≫ ε.hom.app z = ζ.hom ≫ t.map l.hom := by
  intro K p t
  have hb : ∀ U : Over S, (t.obj U).base = U :=
    fun U => Functor.congr_obj (trivialTorsorFunctor_forget G) U
  have htmap : ∀ {U V : Over S} (φ : U ⟶ V),
      (t.map φ).base =
        eqToHom (hb U) ≫ φ ≫ eqToHom (hb V).symm :=
    fun φ => Functor.congr_hom (trivialTorsorFunctor_forget G) φ
  have hsec_map : ∀ {U V : Over S} (φ : U ⟶ V),
      (trivialTorsorPointedFamily G).sec U ≫ ((torsorTotalSpace G).map (t.map φ)).hom =
        (t.map φ).base ≫ (trivialTorsorPointedFamily G).sec V :=
    fun φ => (trivialTorsorPointedFamily G).sec_map φ
  have hgrp : ∀ U : Over S, IsGroupoid ((quotientSlice G.X (Over.mk (𝟙 S))).obj ⟨op U⟩) :=
    fun U => by
      change IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) U)
      infer_instance
  have hcompbase : ∀ {x y z : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
      (φ : x ⟶ y) (ψ : y ⟶ z), (φ ≫ ψ).base = φ.base ≫ ψ.base :=
    fun φ ψ => rfl
  have step1 : ∀ x : Over a,
      ∃ i : t.obj x.left.base ≅ L.obj x.left,
        i.hom.base = eqToHom (hb x.left.base) ≫ eqToHom (h x.left).symm ∧
        (trivialTorsorPointedFamily G).sec x.left.base ≫
            ((torsorTotalSpace G).map i.hom).hom =
          eqToHom (hb x.left.base) ≫ s x.left x.hom ∧
        ∀ g' : t.obj x.left.base ⟶ L.obj x.left,
          g'.base = eqToHom (hb x.left.base) ≫ eqToHom (h x.left).symm →
          (trivialTorsorPointedFamily G).sec x.left.base ≫
              ((torsorTotalSpace G).map g').hom =
            eqToHom (hb x.left.base) ≫ s x.left x.hom → g' = i.hom := by
    intro x
    obtain ⟨g, ⟨hgbase, hgsec⟩, hguniq⟩ :=
      trivialTorsorFunctor_existsUnique_hom G (L.obj x.left)
        (eqToHom (h x.left).symm) (s x.left x.hom) (sp x.left x.hom) (hb x.left.base)
    have hgiso : IsIso g.base := by rw [hgbase]; infer_instance
    haveI : IsIso g := totalCategory_isIso_of_isIso_base (fun U => hgrp U.unop) g hgiso
    exact ⟨asIso g, hgbase, hgsec, fun g' hb' hs' => hguniq g' ⟨hb', hs'⟩⟩
  choose i hi using step1
  have hm' : ∀ {x y : F.CoGrothendieck} (n : x ⟶ y),
      eqToHom (h x).symm ≫ (L.map n).base = n.base ≫ eqToHom (h y).symm := by
    intro x y n
    have h2 := congrArg (fun φ => eqToHom (h x).symm ≫ φ ≫ eqToHom (h y).symm) (hm n)
    simpa using h2
  have step2 : ∀ {x y : Over a} (n : x.left ⟶ y.left),
      t.map n.base ≫ (i y).hom = (i x).hom ≫ L.map n ↔ n ≫ y.hom = x.hom := by
    intro x y n
    have hσA : (trivialTorsorPointedFamily G).sec x.left.base ≫
          ((torsorTotalSpace G).map (t.map n.base ≫ (i y).hom)).hom =
        eqToHom (hb x.left.base) ≫ n.base ≫ s y.left y.hom := by
      calc (trivialTorsorPointedFamily G).sec x.left.base ≫
              ((torsorTotalSpace G).map (t.map n.base ≫ (i y).hom)).hom
          = (trivialTorsorPointedFamily G).sec x.left.base ≫
              ((torsorTotalSpace G).map (t.map n.base)).hom ≫
              ((torsorTotalSpace G).map (i y).hom).hom := by
            simp [Functor.map_comp, Mod.comp_hom']
        _ = (t.map n.base).base ≫ (trivialTorsorPointedFamily G).sec y.left.base ≫
              ((torsorTotalSpace G).map (i y).hom).hom := by
            conv_lhs => rw [← Category.assoc]
            rw [hsec_map, Category.assoc]
        _ = (t.map n.base).base ≫ eqToHom (hb y.left.base) ≫ s y.left y.hom := by
            rw [(hi y).2.1]
        _ = eqToHom (hb x.left.base) ≫ n.base ≫ s y.left y.hom := by
            rw [htmap]; simp
    have hσB : (trivialTorsorPointedFamily G).sec x.left.base ≫
          ((torsorTotalSpace G).map ((i x).hom ≫ L.map n)).hom =
        eqToHom (hb x.left.base) ≫ s x.left x.hom ≫
          ((torsorTotalSpace G).map (L.map n)).hom := by
      calc (trivialTorsorPointedFamily G).sec x.left.base ≫
              ((torsorTotalSpace G).map ((i x).hom ≫ L.map n)).hom
          = (trivialTorsorPointedFamily G).sec x.left.base ≫
              ((torsorTotalSpace G).map (i x).hom).hom ≫
              ((torsorTotalSpace G).map (L.map n)).hom := by
            simp [Functor.map_comp, Mod.comp_hom']
        _ = eqToHom (hb x.left.base) ≫ s x.left x.hom ≫
              ((torsorTotalSpace G).map (L.map n)).hom := by
            conv_lhs => rw [← Category.assoc]
            rw [(hi x).2.1, Category.assoc]
    have hbaseA : (t.map n.base ≫ (i y).hom).base =
        eqToHom (hb x.left.base) ≫ n.base ≫ eqToHom (h y.left).symm := by
      show (t.map n.base).base ≫ (i y).hom.base = _
      rw [htmap, (hi y).1]
      simp
    have hbaseB : ((i x).hom ≫ L.map n).base =
        eqToHom (hb x.left.base) ≫ n.base ≫ eqToHom (h y.left).symm := by
      show (i x).hom.base ≫ (L.map n).base = _
      rw [(hi x).1, Category.assoc, hm']
    constructor
    · intro hnat
      have hσ := congrArg
        (fun φ => (trivialTorsorPointedFamily G).sec x.left.base ≫
          ((torsorTotalSpace G).map φ).hom) hnat
      rw [hσA, hσB] at hσ
      have hEq1 : s x.left x.hom ≫ ((torsorTotalSpace G).map (L.map n)).hom =
          n.base ≫ s y.left y.hom := by
        have h1 : n.base ≫ s y.left y.hom =
            s x.left x.hom ≫ ((torsorTotalSpace G).map (L.map n)).hom :=
          (cancel_epi (eqToHom (hb x.left.base))).mp hσ
        exact h1.symm
      have cart : IsPullback ((torsorTotalSpace G).map (L.map n)).hom
          (L.obj x.left).fiber.π (L.obj y.left).fiber.π (L.map n).base :=
        torsorTotalSpaceCartesianSquare G (L.map n)
      have hcond : (n.base ≫ s y.left y.hom) ≫ (L.obj y.left).fiber.π =
          eqToHom (h x.left).symm ≫ (L.map n).base := by
        rw [Category.assoc, sp, ← hm']
      let w := cart.lift (n.base ≫ s y.left y.hom) (eqToHom (h x.left).symm) hcond
      have hw1 : w ≫ ((torsorTotalSpace G).map (L.map n)).hom =
          n.base ≫ s y.left y.hom :=
        cart.lift_fst _ _ _
      have hw2 : w ≫ (L.obj x.left).fiber.π = eqToHom (h x.left).symm :=
        cart.lift_snd _ _ _
      have hwx : s x.left x.hom = w :=
        cart.hom_ext (hEq1.trans hw1.symm) ((sp x.left x.hom).trans hw2.symm)
      have hwn : s x.left (n ≫ y.hom) = w :=
        cart.hom_ext ((sn n y.hom).trans hw1.symm) ((sp x.left (n ≫ y.hom)).trans hw2.symm)
      exact (su x.left w hw2).unique hwn hwx
    · intro hn
      obtain ⟨g₀, hg₀, hg₀uniq⟩ := trivialTorsorFunctor_existsUnique_hom G (L.obj y.left)
        (n.base ≫ eqToHom (h y.left).symm) (n.base ≫ s y.left y.hom)
        (by rw [Category.assoc, sp]) (hb x.left.base)
      have hA : (t.map n.base ≫ (i y).hom).base =
            eqToHom (hb x.left.base) ≫ (n.base ≫ eqToHom (h y.left).symm) ∧
          (trivialTorsorPointedFamily G).sec x.left.base ≫
            ((torsorTotalSpace G).map (t.map n.base ≫ (i y).hom)).hom =
            eqToHom (hb x.left.base) ≫ (n.base ≫ s y.left y.hom) :=
        ⟨hbaseA, hσA⟩
      have hB : ((i x).hom ≫ L.map n).base =
            eqToHom (hb x.left.base) ≫ (n.base ≫ eqToHom (h y.left).symm) ∧
          (trivialTorsorPointedFamily G).sec x.left.base ≫
            ((torsorTotalSpace G).map ((i x).hom ≫ L.map n)).hom =
            eqToHom (hb x.left.base) ≫ (n.base ≫ s y.left y.hom) := by
        refine ⟨hbaseB, ?_⟩
        rw [hσB]
        have hsn : s x.left x.hom ≫ ((torsorTotalSpace G).map (L.map n)).hom =
            n.base ≫ s y.left y.hom := by
          rw [← hn]
          exact sn n y.hom
        rw [hsn]
      exact (hg₀uniq _ hA).trans (hg₀uniq _ hB).symm
  have hinv : ∀ z : Over a, ((i z).inv).base =
      eqToHom ((hb z.left.base).trans (h z.left).symm).symm := by
    intro z
    have h1 : (i z).hom.base ≫ ((i z).inv).base = 𝟙 _ :=
      congrArg (fun φ => φ.base) (Iso.hom_inv_id (i z))
    rw [(hi z).1, eqToHom_trans] at h1
    have h2 : ((i z).inv).base =
        (eqToIso ((hb z.left.base).trans (h z.left).symm)).inv :=
      Iso.inv_ext' h1
    simpa using h2
  have hnat : ∀ {x y : Over a} (m : x ⟶ y),
      t.map m.left.base ≫ (i y).hom = (i x).hom ≫ L.map m.left := by
    intro x y m
    exact (step2 m.left).mpr m.w
  refine ⟨(NatIso.ofComponents i hnat).symm, ?_, ?_, ?_⟩
  · intro x
    have hleft : ∀ {U V : Over S} (e : U = V),
        (eqToHom e).left = eqToHom (congrArg Over.left e) := fun e => by cases e; rfl
    refine ⟨congrArg Over.left ((hb x.left.base).trans (h x.left).symm).symm, ?_⟩
    show (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map (i x).inv = _
    show (((i x).inv).base).left = eqToHom _
    rw [hinv, hleft]
  · intro x y n g heq
    have heq' : L.map n ≫ (i y).inv = (i x).inv ≫ t.map g := heq
    have hproj := congrArg (fun φ => φ.base) heq'
    have hg : g = n.base := by
      have h2 := congrArg (fun φ => (i x).hom.base ≫ φ ≫ (i y).hom.base) hproj
      have h3 : eqToHom (hb x.left.base) ≫ g ≫ eqToHom (h y.left).symm =
          eqToHom (hb x.left.base) ≫ n.base ≫ eqToHom (h y.left).symm := by
        have h2' : eqToHom ((hb x.left.base).trans (h x.left).symm) ≫ (L.map n).base =
            eqToHom (hb x.left.base) ≫ g ≫ eqToHom (h y.left).symm := by
          simpa [hcompbase, htmap, hinv, (hi x).1, (hi y).1] using h2
        rw [← eqToHom_trans (hb x.left.base) (h x.left).symm, Category.assoc, hm'] at h2'
        exact h2'.symm
      have h4 : g ≫ eqToHom (h y.left).symm = n.base ≫ eqToHom (h y.left).symm :=
        (cancel_epi (eqToHom (hb x.left.base))).mp h3
      exact (cancel_mono (eqToHom (h y.left).symm)).mp h4
    have hnat' : t.map n.base ≫ (i y).hom = (i x).hom ≫ L.map n := by
      rw [← hg]
      have h2 := congrArg (fun φ => (i x).hom ≫ φ ≫ (i y).hom) heq'
      simp only [Category.assoc, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Category.comp_id,
        Category.id_comp] at h2
      exact h2.symm
    have hcomp : n ≫ y.hom = x.hom := (step2 n).mp hnat'
    refine ⟨Over.homMk n hcomp, ⟨?_, ?_⟩, ?_⟩
    · rfl
    · show n.base = g
      exact hg.symm
    · intro m' hm'
      apply Over.OverMorphism.ext
      show m'.left = n
      exact hm'.1
  · intro y b ζ
    have hζinvbase : IsIso (ζ.inv).base := by
      have h1 : IsIso ((Pseudofunctor.CoGrothendieck.forget
          (quotientSlice G.X (Over.mk (𝟙 S)))).map ζ.inv) := inferInstance
      exact h1
    let l : b ≅ y.base :=
      eqToIso (hb b).symm ≪≫ asIso (ζ.inv).base ≪≫ eqToIso (h y)
    have hlhom : l.hom = eqToHom (hb b).symm ≫ (ζ.inv).base ≫ eqToHom (h y) := rfl
    have hθbase : (t.map l.inv ≫ ζ.inv).base =
        eqToHom (hb y.base) ≫ eqToHom (h y).symm := by
      have hmid : eqToHom (hb b).symm ≫ (ζ.inv).base =
          l.hom ≫ eqToHom (h y).symm := by
        simp [hlhom]
      show (t.map l.inv).base ≫ (ζ.inv).base = _
      rw [htmap]
      simp [hmid]
    set lsec : y.base ⟶ ((torsorTotalSpace G).obj (L.obj y)).X :=
      eqToHom (hb y.base).symm ≫ (trivialTorsorPointedFamily G).sec y.base ≫
        ((torsorTotalSpace G).map (t.map l.inv ≫ ζ.inv)).hom with hlsecdef
    have hlsecπ : lsec ≫ (L.obj y).fiber.π = eqToHom (h y).symm := by
      rw [hlsecdef]
      calc (eqToHom (hb y.base).symm ≫ (trivialTorsorPointedFamily G).sec y.base ≫
              ((torsorTotalSpace G).map (t.map l.inv ≫ ζ.inv)).hom) ≫ (L.obj y).fiber.π
          = eqToHom (hb y.base).symm ≫ ((trivialTorsorPointedFamily G).sec y.base ≫
              (((torsorTotalSpace G).map (t.map l.inv ≫ ζ.inv)).hom ≫
                (L.obj y).fiber.π)) := by
            simp only [← Category.assoc]
        _ = eqToHom (hb y.base).symm ≫ ((trivialTorsorPointedFamily G).sec y.base ≫
              ((t.obj y.base).fiber.π ≫ (t.map l.inv ≫ ζ.inv).base)) := by
            rw [torsorTotalSpace_map_π]
        _ = eqToHom (hb y.base).symm ≫ (t.map l.inv ≫ ζ.inv).base := by
            have hsecπ : (trivialTorsorPointedFamily G).sec y.base ≫
                (t.obj y.base).fiber.π = 𝟙 _ :=
              (trivialTorsorPointedFamily G).sec_π y.base
            rw [← Category.assoc ((trivialTorsorPointedFamily G).sec y.base)
              ((t.obj y.base).fiber.π) ((t.map l.inv ≫ ζ.inv).base), hsecπ,
              Category.id_comp]
        _ = eqToHom (h y).symm := by
            simp [hθbase]
    obtain ⟨v, hv, hvuniq⟩ := su y lsec hlsecπ
    have hθ : t.map l.inv ≫ ζ.inv = (i (Over.mk v)).hom := by
      apply (hi (Over.mk v)).2.2
      · exact hθbase
      · show (trivialTorsorPointedFamily G).sec y.base ≫
            ((torsorTotalSpace G).map (t.map l.inv ≫ ζ.inv)).hom =
          eqToHom (hb y.base) ≫ s y v
        rw [hv, hlsecdef]
        simp
    have h1 : (i (Over.mk v)).hom ≫ (ζ.hom ≫ t.map l.hom) = 𝟙 _ := by
      rw [← hθ]
      simp [← Functor.map_comp]
    have hfinal : (i (Over.mk v)).inv = ζ.hom ≫ t.map l.hom :=
      (Iso.inv_ext' h1).symm
    refine ⟨Over.mk v, Iso.refl y, l, ?_⟩
    simp only [Iso.refl_hom, Iso.symm_hom, NatIso.ofComponents_inv_app]
    rw [L.map_id y, Category.id_comp]
    exact hfinal

end HodgeAtoms
