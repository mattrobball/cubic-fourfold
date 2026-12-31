module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.schemeActionLabelsMap
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.schemeActionPointsMap
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.schemeActionLabelsMap
public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory
namespace HodgeAtoms.Stack
universe u
variable {S : Scheme.{u}} (G : Grp (Over S))
set_option cleanup.letToHave false
local notation "D" => Grothendieck (deloopedPresheaf (yonedaGrp.obj G))

/-- An arrow of marked labels expresses the action on the corresponding sections. -/
theorem markedLabel_aligned {P Q : Mod (Over S) G.X} (m : Q ⟶ P)
    (l : SchemeActionLabels G P) (k : SchemeActionLabels G Q)
    {x y : D} (s : x.base.unop ⟶ P.X) (r : y.base.unop ⟶ Q.X)
    (hl : l = ⟨x, ⟨⟨s⟩⟩⟩) (hk : k = ⟨y, ⟨⟨r⟩⟩⟩)
    (e : l.base = x) (e' : k.base = y) (f : x ⟶ y)
    (a : l ⟶ (schemeActionLabelsMap G m).obj k)
    (ha : a.base = eqToHom e ≫ f ≫ eqToHom e'.symm) :
    (show y.base.unop ⟶ G.X from f.fiber) • (f.base.unop ≫ s) = r ≫ m.hom := by
  subst l k
  have h : a.base = f := by simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using ha
  have h' : (schemeActionPoints G P.X).map a.base s = r ≫ m.hom := by
    exact Discrete.eq_of_hom a.fiber
  rw [h] at h'
  exact h'


/-- The marked points of the chart are sections compatible with every labelled arrow. -/
theorem markedChart_sections
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (Φ : A.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G A)
    (l : ∀ z : A.action.Grothendieck,
        SchemeActionLabels G ((torsorTotalSpace G).obj (Φ.obj (op z)).base))
    (base : ∀ z, (l z).base = z.base)
    (sec : ∀ z, HEq ((l z).fiber.down.as ≫ (Φ.obj (op z)).base.fiber.π) (𝟙 z.base.base.unop))
    (lift : ∀ {z z' : A.action.Grothendieck} (h : z ⟶ z'),
        ∃ a : l z ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map (Φ.map h.op).base)).obj (l z'),
          a.base = eqToHom (base z) ≫ h.base ≫ eqToHom (base z').symm) :
    ∃ s : ∀ z : A.action.Grothendieck, z.base.base.unop ⟶
        ((torsorTotalSpace G).obj (Φ.obj (op z)).base).X,
      (∀ z, l z = ⟨z.base, ⟨⟨s z⟩⟩⟩) ∧
      (∀ z, HEq (s z ≫ (Φ.obj (op z)).base.fiber.π) (𝟙 z.base.base.unop)) ∧
      ∀ {z z' : A.action.Grothendieck} (h : z ⟶ z'),
        (show z'.base.base.unop ⟶ G.X from h.base.fiber) • (h.base.base.unop ≫ s z) =
          s z' ≫ ((torsorTotalSpace G).map (Φ.map h.op).base).hom := by
  have align (P : Mod (Over S) G.X) (k : SchemeActionLabels G P) (x : D) (e : k.base = x) :
      ∃ s : x.base.unop ⟶ P.X, k = ⟨x, ⟨⟨s⟩⟩⟩ := by
    subst x
    exact ⟨k.fiber.down.as, rfl⟩
  choose s hs using fun z => align _ (l z) _ (base z)
  refine ⟨s, hs, ?_, ?_⟩
  · intro z
    have hz := sec z
    rw [hs z] at hz
    exact hz
  · intro z z' h
    obtain ⟨a, ha⟩ := lift h
    exact markedLabel_aligned G _ (l z) (l z') (s z) (s z') (hs z) (hs z') (base z) (base z') h.base a ha

end HodgeAtoms.Stack
